import Mathlib

def wishpool_target_prop : Prop :=
  ∀ (A B : Type) [CommRing A] [CommRing B]
    [Algebra ℂ A] [Algebra ℂ B] [Nontrivial A] [Nontrivial B]
    [IsReduced A] [IsReduced B]
    [Algebra.FiniteType ℂ A] [Algebra.FiniteType ℂ B]
    (gA : ℕ → Submodule ℂ A) (gB : ℕ → Submodule ℂ B)
    [GradedAlgebra gA] [GradedAlgebra gB]
    (α : ℂˣ →* (A ≃ₐ[ℂ] A)) (β : ℂˣ →* (B ≃ₐ[ℂ] B)),
    (∀ (t : ℂˣ) (n : ℕ) (a : A),
      a ∈ gA n → α t a = (t : ℂ) ^ n • a) →
    (∀ (t : ℂˣ) (n : ℕ) (b : B),
      b ∈ gB n → β t b = (t : ℂ) ^ n • b) →
    Set.Finite {x : A →ₐ[ℂ] ℂ | ∀ (t : ℂˣ) (a : A), x (α t a) = x a} →
    Set.Finite {y : B →ₐ[ℂ] ℂ | ∀ (t : ℂˣ) (b : B), y (β t b) = y b} →
    Nonempty (B ≃ₐ[ℂ] A) →
    ∃ (φ : B ≃ₐ[ℂ] A) (h : A ≃ₐ[ℂ] A),
      Set.range (fun t : ℂˣ => (h.symm.trans (α t)).trans h) =
        Set.range (fun t : ℂˣ => (φ.symm.trans (β t)).trans φ)

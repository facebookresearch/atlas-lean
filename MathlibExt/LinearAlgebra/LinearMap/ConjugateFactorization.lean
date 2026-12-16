/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Module.Submodule.Equiv

/-!
# Factorizations of invertible linear maps through another space

For bijective linear endomorphisms `A` of `U` and `B` of `W`, there are linear maps
`X : W → U` and `Y : U → W` with `A = X ∘ Y` and `B = Y ∘ X` if and only if `A` and `B` are
conjugate by a linear equivalence `U ≃ W`. In a factorization, `Y` is injective because `A` is and
surjective because `B` is, and it conjugates `A` to `B`; conversely a conjugating equivalence `e`
gives `X = A ∘ e⁻¹` and `Y = e`.
-/

@[expose] public section

namespace LinearMap

/-- Bijective endomorphisms `A` of `U` and `B` of `W` factor as `A = X ∘ Y`, `B = Y ∘ X` if and
only if they are conjugate by a linear equivalence. -/
theorem exists_comp_eq_comp_iff_exists_linearEquiv_conj
    {𝕜 U W : Type*}
    [Field 𝕜]
    [AddCommGroup U] [Module 𝕜 U]
    [AddCommGroup W] [Module 𝕜 W]
    (A : U →ₗ[𝕜] U) (B : W →ₗ[𝕜] W)
    (hA_bij : Function.Bijective A)
    (hB_bij : Function.Bijective B) :
    (∃ (X : W →ₗ[𝕜] U) (Y : U →ₗ[𝕜] W),
        A = X.comp Y ∧ B = Y.comp X) ↔
      ∃ e : U ≃ₗ[𝕜] W, ∀ u : U, e (A u) = B (e u) := by
  constructor
  · rintro ⟨X, Y, hAfac, hBfac⟩
    have hYinj : Function.Injective Y := by
      intro u v huv
      apply hA_bij.1
      calc
        A u = X (Y u) := by
          rw [hAfac]
          rfl
        _ = X (Y v) := congrArg (fun z => X z) huv
        _ = A v := by
          rw [hAfac]
          rfl
    have hYsurj : Function.Surjective Y := by
      intro w
      rcases hB_bij.2 w with ⟨w', hw'⟩
      refine ⟨X w', ?_⟩
      calc
        Y (X w') = B w' := by
          rw [hBfac]
          rfl
        _ = w := hw'
    let e : U ≃ₗ[𝕜] W :=
      LinearEquiv.ofBijective Y ⟨hYinj, hYsurj⟩
    refine ⟨e, ?_⟩
    intro u
    change Y (A u) = B (Y u)
    calc
      Y (A u) = Y (X (Y u)) := by
        rw [hAfac]
        rfl
      _ = B (Y u) := by
        rw [hBfac]
        rfl
  · rintro ⟨e, he⟩
    refine
      ⟨A.comp e.symm.toLinearMap, e.toLinearMap, ?_, ?_⟩
    · ext u
      simp
    · ext w
      change B w = e (A (e.symm w))
      symm
      simpa using he (e.symm w)
end LinearMap

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper

/-!
# Global functions on a proper integral scheme with a rational point

Let `K` be a field and `X` an integral scheme, proper over `K`, with a `K`-rational point. Then the
structure map `K → Γ(X, O_X)` is an isomorphism.

The ring `Γ(X, O_X)` is a domain, finite over `K` (Mathlib's
`AlgebraicGeometry.finite_appTop_of_universallyClosed`), hence a field. The rational point
`s : Spec K ⟶ X` gives a ring map `Γ(X, O_X) → K` that is a left inverse of the structure map.
It is injective, being a ring map out of a field, so the structure map is also surjective.

## Main results

* `AlgebraicGeometry.isIso_appTop_of_isIntegral_of_isProper`: for an integral scheme `X` proper
  over a field `K` with a `K`-rational point, the structure map `K → Γ(X, O_X)` is an isomorphism.

## References

* B. Conrad, *Minimal models for elliptic curves* (21 November 2015), proof of Theorem 2.6, p. 3.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Global functions on a proper integral scheme with a rational point.** Let `K` be a field and
`X` an integral scheme with a proper morphism `f : X ⟶ Spec K` and a `K`-rational point, a section
`s : Spec K ⟶ X` of `f`. Then the structure map `K → Γ(X, O_X)` is an isomorphism.

This is the step `K = H⁰(E, O_E)` for an elliptic curve `E` over `K` in the proof of Theorem 2.6
in B. Conrad, *Minimal models for elliptic curves* (21 November 2015), p. 3. -/
theorem isIso_appTop_of_isIntegral_of_isProper {K : Type u} [Field K] {X : Scheme.{u}}
    [IsIntegral X] (f : X ⟶ Spec (CommRingCat.of K)) [IsProper f]
    (s : Spec (CommRingCat.of K) ⟶ X) (hs : s ≫ f = 𝟙 _) :
    IsIso ((Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop) := by
  set φ := (Scheme.ΓSpecIso (CommRingCat.of K)).inv ≫ f.appTop with hφ
  set σ := s.appTop ≫ (Scheme.ΓSpecIso (CommRingCat.of K)).hom with hσ
  -- `σ` is a left inverse of `φ`
  have hσφ : φ ≫ σ = 𝟙 _ := by
    rw [hφ, hσ, Category.assoc, ← Category.assoc f.appTop, ← Scheme.Hom.comp_appTop, hs]
    simp
  -- `Γ(X, O_X)` is a field, being a domain finite over `K`
  have hfin : φ.hom.Finite := by
    rw [hφ, CommRingCat.hom_comp]
    exact RingHom.Finite.comp (finite_appTop_of_universallyClosed K f)
      (RingHom.Finite.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of K)).commRingCatIsoToRingEquiv.symm.surjective)
  let := φ.hom.toAlgebra
  have : Algebra.IsIntegral K Γ(X, ⊤) := ⟨hfin.to_isIntegral⟩
  have hφinj : Function.Injective φ.hom := by
    intro a b hab
    have := congrArg σ.hom hab
    rwa [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hσφ, CommRingCat.id_apply,
      CommRingCat.id_apply] at this
  have hfield : IsField Γ(X, ⊤) :=
    (Algebra.IsIntegral.isField_iff_isField hφinj).mp (Field.toIsField K)
  -- so `σ` is injective, and `φ` is surjective
  let := hfield.toField
  have hσinj : Function.Injective σ.hom := σ.hom.injective
  rw [ConcreteCategory.isIso_iff_bijective]
  refine ⟨hφinj, fun a => ⟨σ.hom a, hσinj ?_⟩⟩
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, hσφ, Category.comp_id]

end AlgebraicGeometry

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.RingTheory.AdjoinRoot
public import MathlibExt.RingTheory.Etale.AdjoinRootPowSub

/-!
# The scheme of `l`-th roots of unity over a scheme

For a scheme `X` and `l : ℕ`, `rootsOfUnityScheme X l` is `X ×_ℤ Spec ℤ[t]/(tˡ - 1)`, with its
projection `rootsOfUnitySchemeHom X l` to `X`. For `l ≥ 1` this is the scheme `μ_{l,X}` of `l`-th
roots of unity over `X`; for `l = 0` the relation `t⁰ - 1 = 0` is trivial and it is the affine line
`𝔸¹_X`, not the kernel `μ₀` of the zeroth-power map on units. If `l ≥ 1` is invertible on `X`, the
projection is finite and étale (`isFinite_and_etale_rootsOfUnitySchemeHom`).

The map `X → Spec ℤ` is the unique one (`AlgebraicGeometry.specZIsTerminal`); it factors through
the global sections, `X → Spec Γ(X, ⊤) → Spec ℤ`. Over `Spec Γ(X, ⊤)` the fibre product is
`Spec (Γ(X, ⊤) ⊗[ℤ] ℤ[t]/(tˡ - 1))`, which is `Γ(X, ⊤)[t]/(tˡ - 1)` (Mathlib's
`AdjoinRoot.tensorAlgEquiv`), finite étale over `Γ(X, ⊤)` when `l` is a unit there
(`AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit`); `rootsOfUnitySchemeHom X l` is its base
change along `X → Spec Γ(X, ⊤)`.
-/

@[expose] public noncomputable section

namespace MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

open _root_.AlgebraicGeometry _root_.CategoryTheory _root_.CategoryTheory.Limits Polynomial
open scoped TensorProduct

/-- The `ℤ`-algebra `ℤ[t]/(tˡ - 1)`. -/
abbrev rootsOfUnityAlgebra (l : ℕ) : Type := AdjoinRoot (X ^ l - C (1 : ℤ))

/-- The map `Spec ℤ[t]/(tˡ - 1) → Spec ℤ`. -/
def specRootsOfUnityAlgebra (l : ℕ) :
    Spec (CommRingCat.of (rootsOfUnityAlgebra l)) ⟶ Spec (CommRingCat.of ℤ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℤ (rootsOfUnityAlgebra l)))

/-- The scheme `X ×_ℤ Spec ℤ[t]/(tˡ - 1)` over `X`. For `l ≥ 1` it is the scheme `μ_{l,X}` of
`l`-th roots of unity over `X`; for `l = 0` it is the affine line over `X`. -/
def rootsOfUnityScheme (X : Scheme.{0}) (l : ℕ) : Scheme.{0} :=
  pullback (specZIsTerminal.from X) (specRootsOfUnityAlgebra l)

/-- The projection `X ×_ℤ Spec ℤ[t]/(tˡ - 1) → X`, which is `μ_{l,X} → X` for `l ≥ 1`. -/
def rootsOfUnitySchemeHom (X : Scheme.{0}) (l : ℕ) : rootsOfUnityScheme X l ⟶ X :=
  pullback.fst _ _

variable (X : Scheme.{0}) (l : ℕ)

-- For `l ≠ 0`, `ℤ[t]/(tˡ - 1)` is finite over `ℤ`, so `μ_{l,X} → X` is finite.
theorem isFinite_rootsOfUnitySchemeHom [NeZero l] : IsFinite (rootsOfUnitySchemeHom X l) := by
  have : Module.Finite ℤ (rootsOfUnityAlgebra l) :=
    (monic_X_pow_sub_C (1 : ℤ) (NeZero.ne l)).finite_adjoinRoot
  have hg : IsFinite (specRootsOfUnityAlgebra l) := by
    rw [specRootsOfUnityAlgebra, IsFinite.SpecMap_iff]
    exact RingHom.finite_algebraMap.2 this
  exact MorphismProperty.of_isPullback (P := @IsFinite)
    (IsPullback.of_hasPullback (specZIsTerminal.from X) (specRootsOfUnityAlgebra l)).flip hg

-- If `l` is a unit in a commutative ring `R`, then `R ⊗[ℤ] ℤ[t]/(tˡ - 1)` is étale over `R`.
theorem etale_tensor_rootsOfUnityAlgebra (R : Type) [CommRing R] (hl : IsUnit (l : R)) :
    Algebra.Etale R (R ⊗[ℤ] rootsOfUnityAlgebra l) := by
  -- the polynomial `tˡ - 1` over `R ⊗[ℤ] ℤ`
  have hq : (X ^ l - C (1 : ℤ)).map
      (Algebra.TensorProduct.includeRight (R := ℤ) (A := R) (B := ℤ)).toRingHom =
      X ^ l - C (1 : R ⊗[ℤ] ℤ) := by
    simp
  have hl' : IsUnit (l : R ⊗[ℤ] ℤ) := by
    simpa using hl.map (Algebra.TensorProduct.includeLeftRingHom (R := ℤ) (A := R) (B := ℤ))
  have h1 : Algebra.Etale (R ⊗[ℤ] ℤ) (AdjoinRoot (X ^ l - C (1 : R ⊗[ℤ] ℤ))) :=
    (AdjoinRoot.etale_and_finite_X_pow_sub_C_of_isUnit l 1 hl' isUnit_one).1
  have h2 : Algebra.Etale R (R ⊗[ℤ] ℤ) :=
    Algebra.Etale.of_equiv (Algebra.TensorProduct.rid ℤ R R).symm
  have h3 : Algebra.Etale R (AdjoinRoot (X ^ l - C (1 : R ⊗[ℤ] ℤ))) :=
    Algebra.Etale.comp R (R ⊗[ℤ] ℤ) _
  exact Algebra.Etale.of_equiv (AdjoinRoot.tensorAlgEquiv (X ^ l - C (1 : ℤ)) _ hq).symm

-- If `l` is invertible on `X`, then `μ_{l,X} → X` is étale.
theorem etale_rootsOfUnitySchemeHom (hl : IsUnit (l : Γ(X, ⊤))) :
    Etale (rootsOfUnitySchemeHom X l) := by
  -- the fibre product over `Spec ℤ` of `Spec Γ(X, ⊤)` and `Spec ℤ[t]/(tˡ - 1)` is étale over
  -- `Spec Γ(X, ⊤)`
  have hh : Etale (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤))))
      (specRootsOfUnityAlgebra l)) := by
    have : pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤))))
        (specRootsOfUnityAlgebra l) =
        (pullbackSpecIso ℤ Γ(X, ⊤) (rootsOfUnityAlgebra l)).hom ≫
          Spec.map (CommRingCat.ofHom
            (algebraMap Γ(X, ⊤) (Γ(X, ⊤) ⊗[ℤ] rootsOfUnityAlgebra l))) := by
      rw [← pullbackSpecIso_inv_fst, Iso.hom_inv_id_assoc]
      rfl
    have hk : Etale (Spec.map (CommRingCat.ofHom
        (algebraMap Γ(X, ⊤) (Γ(X, ⊤) ⊗[ℤ] rootsOfUnityAlgebra l)))) := by
      rw [HasRingHomProperty.Spec_iff (P := @Etale)]
      exact RingHom.etale_algebraMap.2 (etale_tensor_rootsOfUnityAlgebra l Γ(X, ⊤) hl)
    rw [this]
    have : IsOpenImmersion (pullbackSpecIso ℤ Γ(X, ⊤) (rootsOfUnityAlgebra l)).hom :=
      IsOpenImmersion.of_isIso _
    have h3 : Etale (pullbackSpecIso ℤ Γ(X, ⊤) (rootsOfUnityAlgebra l)).hom :=
      Etale.instOfIsOpenImmersion _
    exact @Etale.etale_comp _ _ _ _ _ h3 hk
  -- `μ_{l,X} → X` is the base change of that along `X → Spec Γ(X, ⊤)`
  have hsq : IsPullback
      (pullback.lift (pullback.fst (specZIsTerminal.from X) (specRootsOfUnityAlgebra l) ≫
          X.toSpecΓ)
        (pullback.snd (specZIsTerminal.from X) (specRootsOfUnityAlgebra l))
        (by rw [Category.assoc]; exact specZIsTerminal.hom_ext _ _))
      (pullback.fst (specZIsTerminal.from X) (specRootsOfUnityAlgebra l))
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤))))
        (specRootsOfUnityAlgebra l)) X.toSpecΓ := by
    refine IsPullback.of_right (h₁₂ := pullback.snd _ (specRootsOfUnityAlgebra l))
      (h₂₂ := Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤))))
      (v₁₃ := specRootsOfUnityAlgebra l) ?_ (by simp) (IsPullback.of_hasPullback _ _).flip
    rw [pullback.lift_snd, show X.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (algebraMap ℤ Γ(X, ⊤))) =
      specZIsTerminal.from X from specZIsTerminal.hom_ext _ _]
    exact (IsPullback.of_hasPullback (specZIsTerminal.from X) (specRootsOfUnityAlgebra l)).flip
  exact MorphismProperty.of_isPullback (P := @Etale) hsq hh

/-- **The scheme of `l`-th roots of unity is finite étale.** Let `X` be a scheme and `l ≥ 1` an
integer invertible on `X`. Then the projection `μ_{l,X} → X` from the scheme of `l`-th roots of
unity `μ_{l,X} = X ×_ℤ Spec ℤ[t]/(tˡ - 1)` is finite and étale. -/
theorem isFinite_and_etale_rootsOfUnitySchemeHom [NeZero l] (hl : IsUnit (l : Γ(X, ⊤))) :
    IsFinite (rootsOfUnitySchemeHom X l) ∧ Etale (rootsOfUnitySchemeHom X l) :=
  ⟨isFinite_rootsOfUnitySchemeHom X l, etale_rootsOfUnitySchemeHom X l hl⟩

end MathlibExt.AlgebraicGeometry.RootsOfUnityScheme

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
-- Author: @toskua
module

public import MathlibExt.Algebra.Category.ModuleCat.TrivSqZeroExtResidueExt
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexShift
public meta import Lean.Elab.Tactic.Omega

/-!
# The signed degree-one lift of the periodic residue resolution

For a commutative ring `k`, let `K` be the integer-indexed cochain complex of the lifted
periodic residue resolution. The degree-one endomorphism cochain of `K` has coefficient
`(-1)^n` from degree `-(n+1)` to degree `-n`. The cocycle equation holds because
consecutive signs are opposite and scalar multiplication commutes with epsilon
multiplication.

This cocycle defines a map `K → K⟦1⟧`. Its degree-minus-one coefficient is one, so
composing with the shifted augmentation gives the quotient augmentation cocycle
representing the degree-one unit class.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex Opposite
open scoped ModuleCat.Algebra

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "P" => projectiveResolutionULift.{u, v} k
local notation "K" => P.cochainComplex

/-- Negating the scalar negates its endomorphism of the lifted regular module. -/
theorem scalarRegularMapULift_neg (c : k) :
    scalarRegularMapULift.{u, v} k (-c) = -scalarRegularMapULift.{u, v} k c := by
  have h : scalarRegularMap k (-c) = -scalarRegularMap k c := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro r
    change algebraMap k (TrivSqZeroExt k k) (-c) * r =
      -(algebraMap k (TrivSqZeroExt k k) c * r)
    rw [map_neg, neg_mul]
  change (ModuleCat.uliftFunctor.{v, u} (TrivSqZeroExt k k)).map
      (scalarRegularMap k (-c)) =
    -(ModuleCat.uliftFunctor.{v, u} (TrivSqZeroExt k k)).map (scalarRegularMap k c)
  rw [h, Functor.map_neg]

/-- Lifted scalar endomorphisms commute with the epsilon differential. -/
@[reassoc]
theorem scalarRegularMapULift_differential (c : k) :
    scalarRegularMapULift.{u, v} k c ≫ differentialULift.{u, v} k =
      differentialULift.{u, v} k ≫ scalarRegularMapULift.{u, v} k c := by
  have h := (scalarComplexMapULift.{u, v} k c).comm 1 0
  simpa only [scalarComplexMapULift_f, projectiveResolutionULift_d] using h

/-- Consecutive scalar signs satisfy the degree-one anticommutation equation. -/
theorem signedUnit_scalar_anti (n : ℕ) :
    scalarRegularMapULift.{u, v} k ((-1 : k) ^ (n + 1)) ≫ differentialULift.{u, v} k +
        differentialULift.{u, v} k ≫ scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) = 0 := by
  rw [pow_succ, mul_neg_one, scalarRegularMapULift_neg, Preadditive.neg_comp,
    scalarRegularMapULift_differential]
  exact neg_add_cancel _

/-- The signed degree-one endomorphism cochain of the integer-indexed resolution complex. -/
def signedUnitCochain : Cochain K K 1 :=
  Cochain.mk (fun p q hpq =>
    if hq : q ≤ 0 then
      (P.cochainComplexXIso p ((-q).toNat + 1) (by omega)).hom ≫
        scalarRegularMapULift.{u, v} k ((-1 : k) ^ (-q).toNat) ≫
        (P.cochainComplexXIso q (-q).toNat (by omega)).inv
    else 0)

/-- The component from degree `-(n+1)` to degree `-n` is multiplication by the sign `(-1)^n`. -/
theorem signedUnitCochain_v_negative (n : ℕ) :
    (signedUnitCochain.{u, v} k).v (-(n + 1 : ℤ)) (-n) (by omega) =
      (P.cochainComplexXIso (-(n + 1 : ℤ)) (n + 1) rfl).hom ≫
        scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫
        (P.cochainComplexXIso (-n) n rfl).inv := by
  simp [signedUnitCochain]

/-- The signed cochain component vanishes when its target degree is positive. -/
theorem signedUnitCochain_v_positive (p q : ℤ) (hpq : p + 1 = q) (hq : 0 < q) :
    (signedUnitCochain.{u, v} k).v p q hpq = 0 := by
  simp only [signedUnitCochain, Cochain.mk_v, not_le_of_gt hq, dite_false]

/-- The signed endomorphism cochain has zero differential. -/
theorem signedUnitCochain_delta : δ 1 2 (signedUnitCochain.{u, v} k) = 0 := by
  apply Cochain.ext
  intro p q hpq
  by_cases hq : q ≤ 0
  · obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat hq
    have hp : p = -(n + 2 : ℤ) := by omega
    subst p
    rw [δ_v 1 2 rfl _ _ _ hpq (-(n + 1 : ℤ)) (-(n + 1 : ℤ)) (by omega) (by omega),
      signedUnitCochain_v_negative k (n + 1), signedUnitCochain_v_negative k n,
      P.cochainComplex_d (-(n + 1 : ℤ)) (-n) (n + 1) n rfl rfl,
      P.cochainComplex_d (-(n + 2 : ℤ)) (-(n + 1 : ℤ)) (n + 2) (n + 1) rfl rfl,
      projectiveResolutionULift_d, projectiveResolutionULift_d]
    have htwo : (2 : ℤ).negOnePow = 1 := by
      exact Int.negOnePow_even 2 ⟨1, rfl⟩
    simp only [htwo, one_smul, Category.assoc, Iso.inv_hom_id_assoc, Cochain.zero_v]
    simpa only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc,
      comp_zero, zero_comp] using congrArg
        (fun f => (P.cochainComplexXIso (-(n + 2 : ℤ)) (n + 2) rfl).hom ≫ f ≫
          (P.cochainComplexXIso (-n) n rfl).inv) (signedUnit_scalar_anti k n)
  · exact (CochainComplex.isZero_of_isStrictlyLE K 0 q (by omega)).eq_of_tgt _ _

/-- The degree-one cocycle defined by the signed endomorphism cochain. -/
def signedUnitCocycle : Cocycle K K 1 :=
  Cocycle.mk (signedUnitCochain.{u, v} k) 2 rfl (signedUnitCochain_delta k)

/-- The signed cocycle as a map from the resolution complex to its shift by one. -/
def signedUnitLift : K ⟶ K⟦(1 : ℤ)⟧ :=
  Cocycle.equivHomShift.symm (signedUnitCocycle.{u, v} k)

/-- The degree-one augmentation cocycle with the quotient map as its nonzero component. -/
def unitAugmentationCocycle : Cocycle K ((CochainComplex.singleFunctor _ 0).obj
    (residueULift.{u, v} k)) 1 :=
  Cocycle.toSingleMk
    ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ quotientAugmentationULift.{u, v} k)
    (by omega) (-2) (by omega) (by
      simp [P.cochainComplex_d (-2) (-1) 2 1 rfl rfl, Category.assoc,
        projectiveResolutionULift_d, differentialULift_comp_quotientAugmentationULift])

/-- Postcomposing the signed cocycle with the augmentation gives the degree-one quotient cocycle. -/
theorem signedUnitCocycle_postcomp_augmentation :
    (signedUnitCocycle.{u, v} k).postcomp P.π' = unitAugmentationCocycle.{u, v} k := by
  apply Subtype.ext
  let e := Cochain.toSingleEquiv (K := K) (X := residueULift.{u, v} k)
    (p := -1) (q := 0) (n := 1) (by omega)
  apply e.injective
  change e ((signedUnitCochain.{u, v} k).comp (Cochain.ofHom P.π') (add_zero 1)) =
    e (e.symm ((P.cochainComplexXIso (-1) 1 rfl).hom ≫
      quotientAugmentationULift.{u, v} k))
  rw [e.apply_symm_apply]
  change (signedUnitCochain.{u, v} k).v (-1) 0 (by omega) ≫ P.π'.f 0 ≫
      (HomologicalComplex.singleObjXSelf (.up ℤ) 0 (residueULift.{u, v} k)).hom = _
  rw [signedUnitCochain_v_negative k 0, P.π'_f_zero, projectiveResolutionULift_π_f_zero]
  simp only [pow_zero, scalarRegularMapULift_one, Category.assoc,
    Iso.inv_hom_id_assoc, Category.id_comp, Category.comp_id]

/-- The signed map followed by the shifted augmentation corresponds to the degree-one quotient
cocycle. -/
theorem signedUnitLift_augmentation :
    signedUnitLift.{u, v} k ≫ P.π'⟦(1 : ℤ)⟧' =
      Cocycle.equivHomShift.symm (unitAugmentationCocycle.{u, v} k) := by
  rw [signedUnitLift, ← Cocycle.equivHomShift_symm_postcomp,
    signedUnitCocycle_postcomp_augmentation]

end ModuleCat.TrivSqZeroExtPeriodic

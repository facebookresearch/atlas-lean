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

The degree-one endomorphism cochain of the integer projective resolution
has coefficient `(-1)^n` from degree `-(n+1)` to degree `-n`. The two terms
of its native cocycle equation cancel because these coefficients alternate
and scalar multiplication commutes with epsilon multiplication.

The resulting native cocycle gives an actual chain map to the shifted
resolution. At degree `-1` its coefficient is one, so postcomposition with
the shifted original augmentation gives the canonical unit cocycle. These
are maps of the existing resolution; no Ext product is assumed here.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex Opposite
open scoped ModuleCat.Algebra

universe u v

namespace ModuleCat.TrivSqZeroExtPeriodic

variable (k : Type u) [CommRing k]

local notation "P" => projectiveResolutionULift.{u, v} k
local notation "K" => P.cochainComplex

/-- Negation is the actual scalar map negation under native universe lift. -/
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

/-- Scalar commutation is the actual component equation of the existing source chain map. -/
@[reassoc]
theorem scalarRegularMapULift_differential (c : k) :
    scalarRegularMapULift.{u, v} k c ≫ differentialULift.{u, v} k =
      differentialULift.{u, v} k ≫ scalarRegularMapULift.{u, v} k c := by
  have h := (scalarComplexMapULift.{u, v} k c).comm 1 0
  simpa only [scalarComplexMapULift_f, projectiveResolutionULift_d] using h

/-- Consecutive signs satisfy the actual degree-one anticommutation equation. -/
theorem signedUnit_scalar_anti (n : ℕ) :
    scalarRegularMapULift.{u, v} k ((-1 : k) ^ (n + 1)) ≫ differentialULift.{u, v} k +
        differentialULift.{u, v} k ≫ scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) = 0 := by
  rw [pow_succ, mul_neg_one, scalarRegularMapULift_neg, Preadditive.neg_comp,
    scalarRegularMapULift_differential]
  exact neg_add_cancel _

/-- The actual endomorphism cochain uses native negative-degree resolution coordinates. -/
def signedUnitCochain : Cochain K K 1 :=
  Cochain.mk (fun p q hpq =>
    if hq : q ≤ 0 then
      (P.cochainComplexXIso p ((-q).toNat + 1) (by omega)).hom ≫
        scalarRegularMapULift.{u, v} k ((-1 : k) ^ (-q).toNat) ≫
        (P.cochainComplexXIso q (-q).toNat (by omega)).inv
    else 0)

/-- Each actual negative-degree component retains its original scalar and both native charts. -/
theorem signedUnitCochain_v_negative (n : ℕ) :
    (signedUnitCochain.{u, v} k).v (-(n + 1 : ℤ)) (-n) (by omega) =
      (P.cochainComplexXIso (-(n + 1 : ℤ)) (n + 1) rfl).hom ≫
        scalarRegularMapULift.{u, v} k ((-1 : k) ^ n) ≫
        (P.cochainComplexXIso (-n) n rfl).inv := by
  simp [signedUnitCochain]

/-- The cochain is zero whenever its actual target degree is outside the resolution. -/
theorem signedUnitCochain_v_positive (p q : ℤ) (hpq : p + 1 = q) (hq : 0 < q) :
    (signedUnitCochain.{u, v} k).v p q hpq = 0 := by
  simp only [signedUnitCochain, Cochain.mk_v, not_le_of_gt hq, dite_false]

/-- Native differentiation is zero, using the actual epsilon/scalar component cancellation. -/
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

/-- The signed cochain is a genuine native cocycle, not a supplied shifted-map certificate. -/
def signedUnitCocycle : Cocycle K K 1 :=
  Cocycle.mk (signedUnitCochain.{u, v} k) 2 rfl (signedUnitCochain_delta k)

/-- Native cocycle/shift equivalence gives the actual signed resolution lift. -/
def signedUnitLift : K ⟶ K⟦(1 : ℤ)⟧ :=
  Cocycle.equivHomShift.symm (signedUnitCocycle.{u, v} k)

/-- The canonical degree-one augmentation cocycle has the original quotient term. -/
def unitAugmentationCocycle : Cocycle K ((CochainComplex.singleFunctor _ 0).obj
    (residueULift.{u, v} k)) 1 :=
  Cocycle.toSingleMk
    ((P.cochainComplexXIso (-1) 1 rfl).hom ≫ quotientAugmentationULift.{u, v} k)
    (by omega) (-2) (by omega) (by
      simp [P.cochainComplex_d (-2) (-1) 2 1 rfl rfl, Category.assoc,
        projectiveResolutionULift_d, differentialULift_comp_quotientAugmentationULift])

/-- Postcomposition with the actual original augmentation is the canonical unit cocycle. -/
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

/-- The actual shifted chain-map augmentation retains the same unit cocycle. -/
theorem signedUnitLift_augmentation :
    signedUnitLift.{u, v} k ≫ P.π'⟦(1 : ℤ)⟧' =
      Cocycle.equivHomShift.symm (unitAugmentationCocycle.{u, v} k) := by
  rw [signedUnitLift, ← Cocycle.equivHomShift_symm_postcomp,
    signedUnitCocycle_postcomp_augmentation]

end ModuleCat.TrivSqZeroExtPeriodic

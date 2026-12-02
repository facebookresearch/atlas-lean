/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.CochainComplex.TensorHom.FiniteFactorIso
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Tactic.FinCases

/-!
# Nonzero finite-factor Hom–tensor signs and inverse coordinates

The integer complex has rank two in degrees zero and one, with differential E₀₀. Forward
probes in Hom degree one distinguish the source sign `p*b` from `(p+a)*b`; an odd source
degree gives the negative sign. The inverse is tested on nonzero data by projecting its
actual finite sum of inverse pieces, rather than by invoking the general Iso cancellation law.
-/

noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits CochainComplex.HomComplex CochainComplex.ModuleTensor
open scoped TensorProduct ZeroObject

namespace FiniteFactorNonzeroTests

-- Use the same standard integer dictionaries as the generic CommRing-based API.
private abbrev apiIntRing : Ring ℤ := Int.instCommRing.toRing
private abbrev apiIntCommSemiring : CommSemiring ℤ := Int.instCommRing.toCommSemiring
private abbrev apiIntSemiring : Semiring ℤ := Int.instCommRing.toCommSemiring.toSemiring
attribute [local instance] apiIntRing apiIntCommSemiring apiIntSemiring

private abbrev C := ModuleCat.{0} ℤ
private abbrev V := ModuleCat.of ℤ (Fin 2 → ℤ)

private abbrev apiIntLinear : CategoryTheory.Linear ℤ C := ModuleCat.instLinear
attribute [local instance] apiIntLinear

attribute [local instance] CochainComplex.ModuleTensor.tensorHasMapBifunctorAt

private abbrev unitVector : V := fun i => if i = 0 then (1 : ℤ) else 0
private abbrev secondVector : V := fun i => if i = 1 then (1 : ℤ) else 0

private def projection : V ⟶ V :=
  ModuleCat.ofHom ((LinearMap.single ℤ (fun _ : Fin 2 => ℤ) (0 : Fin 2) : ℤ →ₗ[ℤ] (Fin 2 → ℤ)).comp
    (LinearMap.proj (0 : Fin 2)))

private lemma projection_unit : projection.hom unitVector = unitVector := by
  ext i
  fin_cases i <;> rfl

private lemma projection_second : projection.hom secondVector = 0 := by
  ext i
  fin_cases i <;> rfl

private abbrev objects (i : ℤ) : C := if i = 0 ∨ i = 1 then V else 0

private def differential (i : ℤ) : objects i ⟶ objects (i + 1) :=
  if h : i = 0 then by subst i; exact projection else 0

private lemma differential_zero : differential 0 = projection := by
  rw [differential, dite_eq_left rfl]

private lemma differential_other (i : ℤ) (hi : i ≠ 0) : differential i = 0 := by
  rw [differential, dite_eq_right hi]

private abbrev U : CochainComplex C ℤ :=
  CochainComplex.of objects differential (by
    intro i
    by_cases hi : i = 0
    · subst i
      rw [differential_other (0 + 1) (by decide), CategoryTheory.Limits.comp_zero]
    · rw [differential_other i hi, CategoryTheory.Limits.zero_comp])

private lemma U_d_zero : U.d 0 1 = projection :=
  (CochainComplex.of_d objects differential (0 : ℤ)).trans differential_zero

private theorem U_zero (b : ℤ) (hb : ¬ (b = 0 ∨ b = 1)) : IsZero (U.X b) := by
  change IsZero (if b = 0 ∨ b = 1 then V else (0 : C))
  rw [ite_eq_right hb]
  exact isZero_zero C

private instance U_projective (b : ℤ) : Projective (U.X b) := by
  by_cases hb : b = 0 ∨ b = 1
  · change Projective (if b = 0 ∨ b = 1 then V else (0 : C))
    rw [ite_eq_left hb]
    exact ModuleCat.projective_of_free (Module.Free.chooseBasis ℤ (Fin 2 → ℤ))
  · exact (U_zero b hb).projective

private instance U_finite (b : ℤ) : Module.Finite ℤ (U.X b) := by
  by_cases hb : b = 0 ∨ b = 1
  · have hX : U.X b = V := by
      change (if b = 0 ∨ b = 1 then V else (0 : C)) = V
      exact ite_eq_left hb
    rw [hX]
    infer_instance
  · letI : Subsingleton (U.X b) := ModuleCat.subsingleton_of_isZero (U_zero b hb)
    letI : Fintype (U.X b) := Fintype.ofSubsingleton 0
    infer_instance

private theorem U_lo (b : ℤ) (hb : b < 0) : IsZero (U.X b) := U_zero b (by omega)
private theorem U_hi (b : ℤ) (hb : 1 < b) : IsZero (U.X b) := U_zero b (by omega)

private def plusFamily (p : ℤ) : U.X p →ₗ[ℤ] U.X (p + 1) :=
  if h : p = 0 then by subst p; exact projection.hom else 0

private def minusFamily (p : ℤ) : U.X p →ₗ[ℤ] U.X (p + (-1)) :=
  if h : p = 1 then by subst p; exact projection.hom else 0

private abbrev fPlus : Cochain U U 1 := (cochainDiagonalLinearEquiv ℤ U U 1).symm plusFamily
private abbrev fMinus : Cochain U U (-1) :=
  (cochainDiagonalLinearEquiv ℤ U U (-1)).symm minusFamily

private lemma fPlus_v : fPlus.v 0 1 (by decide) = projection := by
  change ModuleCat.ofHom (plusFamily 0) ≫
    (HomologicalComplex.XIsoOfEq U (by decide : (0 : ℤ) + 1 = 1)).hom = projection
  rw [plusFamily, dite_eq_left rfl]
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, ModuleCat.ofHom_hom]

private lemma fMinus_v : fMinus.v 1 0 (by decide) = projection := by
  change ModuleCat.ofHom (minusFamily 1) ≫
    (HomologicalComplex.XIsoOfEq U (by decide : (1 : ℤ) + (-1) = 0)).hom = projection
  rw [minusFamily, dite_eq_left rfl]
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom,
    Category.comp_id, ModuleCat.ofHom_hom]

private abbrev S := complexAt ℤ (linearComplex ℤ U U) U
private abbrev T := complexAt ℤ U U
private abbrev Φ := finiteFactorHomTensorIso ℤ U U U 0 1 U_lo U_hi

private def pairProbe : V ⊗[ℤ] V →ₗ[ℤ] ℤ :=
  TensorProduct.lift ((LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ).smulRight
    (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ))

private lemma pairProbe_tmul (x y : V) : pairProbe (x ⊗ₜ[ℤ] y) = x 0 * y 0 :=
  TensorProduct.lift.tmul _ x y

private def sourcePlus : S.X 2 :=
  mkAt ℤ (linearComplex ℤ U U) U 1 1 2 (by decide) fPlus unitVector

private def sourceMinus : S.X 0 :=
  mkAt ℤ (linearComplex ℤ U U) U (-1) 1 0 (by decide) fMinus unitVector

private abbrev forwardPlus : Cochain U T 2 := (homTensorDegree ℤ U U U 2).hom sourcePlus
private abbrev forwardMinus : Cochain U T 0 := (homTensorDegree ℤ U U U 0).hom sourceMinus

private lemma forwardPlus_cell :
    (forwardPlus.v 0 2 (by decide)).hom unitVector =
      mkAt ℤ U U 1 1 2 (by decide) unitVector unitVector := by
  have h := homTensorDegree_mk_v' ℤ U U U 2 1 1 (by decide) fPlus unitVector
    0 1 2 (by decide) (by decide) unitVector
  rw [fPlus_v, projection_unit] at h
  have hs : ((0 : ℤ) * 1).negOnePow = (1 : ℤˣ) := by decide
  rw [hs, one_smul] at h
  exact h

private lemma forwardMinus_cell :
    (forwardMinus.v 1 1 (by decide)).hom unitVector =
      -mkAt ℤ U U 0 1 1 (by decide) unitVector unitVector := by
  have h := homTensorDegree_mk_v' ℤ U U U 0 (-1) 1 (by decide) fMinus unitVector
    1 0 1 (by decide) (by decide) unitVector
  rw [fMinus_v, projection_unit] at h
  have hs : ((1 : ℤ) * 1).negOnePow = (-1 : ℤˣ) := by decide
  rw [hs] at h
  simpa only [Units.smul_def, neg_one_smul] using h

private def minusHomProbe : Cochain U U (-1) →ₗ[ℤ] ℤ where
  toFun f := (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ)
    ((f.v 1 0 (by decide)).hom unitVector)
  map_add' f g := by
    rw [Cochain.add_v, ModuleCat.hom_add, LinearMap.add_apply]
    exact (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ).map_add _ _
  map_smul' r f := by
    rw [Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply]
    exact (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ).map_smul _ _

private def sourceProbe : Cochain U U (-1) ⊗[ℤ] U.X 1 →ₗ[ℤ] ℤ :=
  TensorProduct.lift (minusHomProbe.smulRight (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ))

private lemma sourceProbe_unit : sourceProbe (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1)) = 1 := by
  calc
    _ = (minusHomProbe.smulRight (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ))
        fMinus (unitVector : U.X 1) := TensorProduct.lift.tmul _ _ _
    _ = 1 := by
      change ((fMinus.v 1 0 (by decide)).hom unitVector) 0 * unitVector 0 = (1 : ℤ)
      simpa only [fMinus_v, projection_unit]

private abbrev sourceProjection := tensorCellProjection ℤ (linearComplex ℤ U U) U (-1) 1 0

private lemma inverse_piece_zero :
    sourceProjection.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardMinus) = 0 := by
  let i := HomologicalComplex.ιMapBifunctor (linearComplex ℤ U U) U
    (ModuleCat.tensorBifunctorAt ℤ) (.up ℤ) 0 0 0 (by decide)
  let x := (cochainTensorFiniteFactorEquiv ℤ U U 0 0 (U.X 0)).symm
    (homTensorFiniteFactorProjected ℤ U U U 0 0 forwardMinus)
  have hi : i ≫ sourceProjection = 0 :=
    tensorCellProjection_ι_eq_zero ℤ (linearComplex ℤ U U) U (-1) 1 0 0 0 (by decide)
      (Or.inr (by decide : (0 : ℤ) ≠ 1))
  have hv : (i ≫ sourceProjection) x = 0 :=
    (congrArg (fun f : ModuleCat.tensorObjAt ℤ ((linearComplex ℤ U U).X 0) (U.X 0) ⟶
      ModuleCat.tensorObjAt ℤ ((linearComplex ℤ U U).X (-1)) (U.X 1) => f x) hi).trans
        (LinearMap.zero_apply x)
  change sourceProjection.hom (i.hom x) = 0
  exact (ModuleCat.comp_apply i sourceProjection x).symm.trans hv

private lemma inverse_piece_one :
    sourceProjection.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardMinus) =
      fMinus ⊗ₜ[ℤ] (unitVector : U.X 1) := by
  let E := cochainTensorFiniteFactorEquiv ℤ U U (-1) 1 (U.X 1)
  let i := HomologicalComplex.ιMapBifunctor (linearComplex ℤ U U) U
    (ModuleCat.tensorBifunctorAt ℤ) (.up ℤ) (-1) 1 0 (by decide)
  let x := E.symm (homTensorFiniteFactorProjected ℤ U U U 0 1 forwardMinus)
  have hi : i ≫ sourceProjection = 𝟙 _ :=
    tensorCellProjection_ι ℤ (linearComplex ℤ U U) U (-1) 1 0 (by decide)
  have hv : sourceProjection.hom (i.hom x) = x :=
    (ModuleCat.comp_apply i sourceProjection x).symm.trans
      ((congrArg (fun f : ModuleCat.tensorObjAt ℤ ((linearComplex ℤ U U).X (-1)) (U.X 1) ⟶
        ModuleCat.tensorObjAt ℤ ((linearComplex ℤ U U).X (-1)) (U.X 1) => f x) hi).trans
          (ModuleCat.id_apply _ x))
  have hp : homTensorFiniteFactorProjected ℤ U U U 0 1 forwardMinus =
      E (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1)) :=
    homTensorFiniteFactorProjected_forward ℤ U U U 0 1
      (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1))
  have hx : x = fMinus ⊗ₜ[ℤ] (unitVector : U.X 1) :=
    (congrArg E.symm hp).trans (E.symm_apply_apply _)
  change sourceProjection.hom (i.hom x) = _
  exact hv.trans hx

private lemma inverse_cell : sourceProjection.hom ((Φ.inv.f 0).hom forwardMinus) =
    fMinus ⊗ₜ[ℤ] (unitVector : U.X 1) := by
  have hi : (Φ.inv.f 0).hom forwardMinus =
      homTensorFiniteFactorInverseDegree ℤ U U U 0 1 0 forwardMinus :=
    LinearMap.congr_fun (finiteFactorHomTensorIso_inv_f ℤ U U U 0 1 U_lo U_hi 0) forwardMinus
  have hs : homTensorFiniteFactorInverseDegree ℤ U U U 0 1 0 forwardMinus =
      homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardMinus +
        homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardMinus := by
    have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    simp only [homTensorFiniteFactorInverseDegree, hIcc, Finset.sum_insert,
      Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_singleton,
      LinearMap.add_apply]
  calc
    _ = sourceProjection.hom
        (homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardMinus +
          homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardMinus) :=
      congrArg sourceProjection.hom (hi.trans hs)
    _ = sourceProjection.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardMinus) +
        sourceProjection.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardMinus) :=
      sourceProjection.hom.map_add _ _
    _ = 0 + (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1)) :=
      congrArg₂ (· + ·) inverse_piece_zero inverse_piece_one
    _ = _ := zero_add _

example : (U.d 0 1).hom unitVector = unitVector ∧ U.d 0 1 ≠ 0 := by
  refine ⟨?_, ?_⟩
  · rw [U_d_zero]
    exact projection_unit
  · intro h
    have hx := congrArg (fun f : U.X 0 ⟶ U.X 1 =>
      (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ) (f.hom unitVector)) h
    rw [U_d_zero, projection_unit] at hx
    change (1 : ℤ) = 0 at hx
    exact one_ne_zero hx

example : (U.d 0 1).hom secondVector = 0 := by
  rw [U_d_zero]
  exact projection_second

example : pairProbe ((tensorCellProjection ℤ U U 1 1 2).hom
    ((((Φ.hom.f 2).hom sourcePlus).v 0 2 (by decide)).hom unitVector)) = (1 : ℤ) := by
  rw [finiteFactorHomTensorIso_hom]
  change pairProbe ((tensorCellProjection ℤ U U 1 1 2).hom
    ((forwardPlus.v 0 2 (by decide)).hom unitVector)) = (1 : ℤ)
  simpa only [forwardPlus_cell, tensorCellProjection_mk, pairProbe_tmul]

example : pairProbe ((tensorCellProjection ℤ U U 0 1 1).hom
    ((((Φ.hom.f 0).hom sourceMinus).v 1 1 (by decide)).hom unitVector)) = (-1 : ℤ) := by
  rw [finiteFactorHomTensorIso_hom]
  change pairProbe ((tensorCellProjection ℤ U U 0 1 1).hom
    ((forwardMinus.v 1 1 (by decide)).hom unitVector)) = (-1 : ℤ)
  simpa only [forwardMinus_cell, map_neg, tensorCellProjection_mk, map_neg, pairProbe_tmul]

example : sourceProbe (sourceProjection.hom ((Φ.inv.f 0).hom forwardMinus)) = (1 : ℤ) ∧
    sourceProjection.hom ((Φ.inv.f 0).hom forwardMinus) ≠ 0 := by
  have hv : sourceProbe (sourceProjection.hom ((Φ.inv.f 0).hom forwardMinus)) = (1 : ℤ) := by
    rw [inverse_cell]
    exact sourceProbe_unit
  refine ⟨hv, ?_⟩
  intro h
  have hbad : (1 : ℤ) = 0 := hv.symm.trans ((congrArg sourceProbe h).trans sourceProbe.map_zero)
  exact one_ne_zero hbad

example : sourceProbe (sourceProjection.hom ((Φ.inv.f 0).hom (-forwardMinus))) = (-1 : ℤ) := by
  rw [map_neg, map_neg, map_neg, inverse_cell, sourceProbe_unit]

-- Two nonzero source summands of total degree zero produce distinct total-degree-one cells.
private abbrev fZero : Cochain U U 0 := Cochain.ofHom (𝟙 U)
private def sourceZero : S.X 0 :=
  mkAt ℤ (linearComplex ℤ U U) U 0 0 0 (by decide) fZero unitVector
private abbrev forwardZero : Cochain U T 0 :=
  (homTensorDegree ℤ U U U 0).hom sourceZero
private def twoSource : S.X 0 := (2 : ℤ) • sourceZero + sourceMinus
private abbrev twoForward : Cochain U T 0 := (Φ.hom.f 0).hom twoSource

private lemma fZero_v : fZero.v 1 1 (by decide) = 𝟙 V := by
  simp only [fZero, Cochain.ofHom_v, HomologicalComplex.id_f]

private lemma forwardZero_cell : (forwardZero.v 1 1 (by decide)).hom unitVector =
    mkAt ℤ U U 1 0 1 (by decide) unitVector unitVector := by
  have h := homTensorDegree_mk_v' ℤ U U U 0 0 0 (by decide) fZero unitVector
    1 1 1 (by decide) (by decide) unitVector
  rw [fZero_v] at h
  simpa only [ModuleCat.id_apply, mul_zero, Int.negOnePow_zero, one_smul] using h

private lemma twoForward_eq : twoForward = (2 : ℤ) • forwardZero + forwardMinus := by
  rw [finiteFactorHomTensorIso_hom]
  change (homTensorDegree ℤ U U U 0).hom ((2 : ℤ) • sourceZero + sourceMinus) = _
  rw [map_add, map_smul]

private lemma twoForward_cell : (twoForward.v 1 1 (by decide)).hom unitVector =
    (2 : ℤ) • mkAt ℤ U U 1 0 1 (by decide) unitVector unitVector +
      -mkAt ℤ U U 0 1 1 (by decide) unitVector unitVector := by
  rw [twoForward_eq, Cochain.add_v, Cochain.smul_v, ModuleCat.hom_add,
    ModuleCat.hom_smul, LinearMap.add_apply, LinearMap.smul_apply,
    forwardZero_cell, forwardMinus_cell]

private def targetZeroProbe (f : Cochain U T 0) : ℤ :=
  pairProbe ((tensorCellProjection ℤ U U 1 0 1).hom ((f.v 1 1 (by decide)).hom unitVector))
private def targetMinusProbe (f : Cochain U T 0) : ℤ :=
  pairProbe ((tensorCellProjection ℤ U U 0 1 1).hom ((f.v 1 1 (by decide)).hom unitVector))

private lemma targetZero_value : targetZeroProbe twoForward = 2 := by
  have hz := tensorCellProjection_mk_eq_zero ℤ U U 1 0 1 0 1 (by decide)
    (Or.inr (by decide : (1 : ℤ) ≠ 0)) unitVector unitVector
  change pairProbe ((tensorCellProjection ℤ U U 1 0 1).hom
    ((twoForward.v 1 1 (by decide)).hom unitVector)) = 2
  simpa only [twoForward_cell, map_add, map_smul, map_neg, tensorCellProjection_mk, hz,
    neg_zero, add_zero, pairProbe_tmul]

private lemma targetMinus_value : targetMinusProbe twoForward = -1 := by
  have hz := tensorCellProjection_mk_eq_zero ℤ U U 0 1 1 1 0 (by decide)
    (Or.inr (by decide : (0 : ℤ) ≠ 1)) unitVector unitVector
  change pairProbe ((tensorCellProjection ℤ U U 0 1 1).hom
    ((twoForward.v 1 1 (by decide)).hom unitVector)) = -1
  simpa only [twoForward_cell, map_add, map_smul, map_neg, hz, tensorCellProjection_mk,
    smul_zero, zero_add, pairProbe_tmul]

private def zeroHomProbe : Cochain U U 0 →ₗ[ℤ] ℤ where
  toFun f := (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ)
    ((f.v 1 1 (by decide)).hom unitVector)
  map_add' f g := by
    rw [Cochain.add_v, ModuleCat.hom_add, LinearMap.add_apply]
    exact (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ).map_add _ _
  map_smul' r f := by
    rw [Cochain.smul_v, ModuleCat.hom_smul, LinearMap.smul_apply]
    exact (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ).map_smul _ _

private def zeroSourceProbe : Cochain U U 0 ⊗[ℤ] U.X 0 →ₗ[ℤ] ℤ :=
  TensorProduct.lift (zeroHomProbe.smulRight (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ))
private abbrev sourceProjectionZero := tensorCellProjection ℤ (linearComplex ℤ U U) U 0 0 0

private lemma zeroSourceProbe_unit : zeroSourceProbe (fZero ⊗ₜ[ℤ] (unitVector : U.X 0)) = 1 := by
  calc
    _ = (zeroHomProbe.smulRight (LinearMap.proj (0 : Fin 2) : V →ₗ[ℤ] ℤ))
        fZero (unitVector : U.X 0) := TensorProduct.lift.tmul _ _ _
    _ = 1 := by
      change ((fZero.v 1 1 (by decide)).hom unitVector) 0 * unitVector 0 = (1 : ℤ)
      simpa only [fZero_v]

private lemma piece_zero_zero :
    homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardZero = sourceZero := by
  have h := homTensorFiniteFactorInversePiece_forward ℤ U U U 0 0 0 (by decide)
    (fZero ⊗ₜ[ℤ] (unitVector : U.X 0))
  simpa only [forwardZero, sourceZero, mkAt] using h

private lemma piece_one_minus :
    homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardMinus = sourceMinus := by
  have h := homTensorFiniteFactorInversePiece_forward ℤ U U U 0 (-1) 1 (by decide)
    (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1))
  simpa only [forwardMinus, sourceMinus, mkAt] using h

private lemma piece_zero_minus :
    homTensorFiniteFactorInversePiece ℤ U U U 0 0 forwardMinus = 0 := by
  have h := homTensorFiniteFactorInversePiece_forward_eq_zero ℤ U U U 0 (-1) 1 0
    (by decide) (by decide) (fMinus ⊗ₜ[ℤ] (unitVector : U.X 1))
  simpa only [forwardMinus, sourceMinus, mkAt] using h

private lemma piece_one_zero :
    homTensorFiniteFactorInversePiece ℤ U U U 0 1 forwardZero = 0 := by
  have h := homTensorFiniteFactorInversePiece_forward_eq_zero ℤ U U U 0 0 0 1
    (by decide) (by decide) (fZero ⊗ₜ[ℤ] (unitVector : U.X 0))
  simpa only [forwardZero, sourceZero, mkAt] using h

private lemma two_inverse : (Φ.inv.f 0).hom twoForward = (2 : ℤ) • sourceZero + sourceMinus := by
  have hi : (Φ.inv.f 0).hom twoForward =
      homTensorFiniteFactorInverseDegree ℤ U U U 0 1 0 twoForward :=
    LinearMap.congr_fun (finiteFactorHomTensorIso_inv_f ℤ U U U 0 1 U_lo U_hi 0) twoForward
  have hs : homTensorFiniteFactorInverseDegree ℤ U U U 0 1 0 twoForward =
      homTensorFiniteFactorInversePiece ℤ U U U 0 0 twoForward +
        homTensorFiniteFactorInversePiece ℤ U U U 0 1 twoForward := by
    have hIcc : Finset.Icc (0 : ℤ) 1 = {0, 1} := by decide
    simp only [homTensorFiniteFactorInverseDegree, hIcc, Finset.sum_insert,
      Finset.mem_singleton, zero_ne_one, not_false_eq_true, Finset.sum_singleton,
      LinearMap.add_apply]
  calc
    _ = homTensorFiniteFactorInversePiece ℤ U U U 0 0 twoForward +
        homTensorFiniteFactorInversePiece ℤ U U U 0 1 twoForward := hi.trans hs
    _ = (2 : ℤ) • sourceZero + sourceMinus := by
      simp only [twoForward_eq, map_add, map_smul, piece_zero_zero, piece_zero_minus,
        piece_one_zero, piece_one_minus, smul_zero, zero_add, add_zero]

private lemma projection_zero_zero :
    sourceProjectionZero.hom sourceZero = fZero ⊗ₜ[ℤ] (unitVector : U.X 0) := by
  simpa only [sourceProjectionZero, sourceZero] using
    tensorCellProjection_mk ℤ (linearComplex ℤ U U) U 0 0 0 (by decide) fZero unitVector

private lemma projection_minus_minus :
    sourceProjection.hom sourceMinus = fMinus ⊗ₜ[ℤ] (unitVector : U.X 1) := by
  simpa only [sourceProjection, sourceMinus] using
    tensorCellProjection_mk ℤ (linearComplex ℤ U U) U (-1) 1 0 (by decide) fMinus unitVector

private lemma projection_zero_minus : sourceProjectionZero.hom sourceMinus = 0 := by
  simpa only [sourceProjectionZero, sourceMinus] using
    tensorCellProjection_mk_eq_zero ℤ (linearComplex ℤ U U) U 0 0 0 (-1) 1 (by decide)
      (Or.inr (by decide : (1 : ℤ) ≠ 0)) fMinus unitVector

private lemma projection_minus_zero : sourceProjection.hom sourceZero = 0 := by
  simpa only [sourceProjection, sourceZero] using
    tensorCellProjection_mk_eq_zero ℤ (linearComplex ℤ U U) U (-1) 1 0 0 0 (by decide)
      (Or.inr (by decide : (0 : ℤ) ≠ 1)) fZero unitVector

example : targetZeroProbe twoForward = 2 ∧ targetMinusProbe twoForward = -1 ∧ twoForward ≠ 0 := by
  refine ⟨targetZero_value, targetMinus_value, ?_⟩
  intro h
  have h0 : targetMinusProbe (0 : Cochain U T 0) = 0 := by
    simp only [targetMinusProbe, Cochain.zero_v, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
  have hv : (0 : ℤ) = -1 :=
    h0.symm.trans ((congrArg targetMinusProbe h).symm.trans targetMinus_value)
  exact (by decide : (0 : ℤ) ≠ -1) hv

example : zeroSourceProbe (sourceProjectionZero.hom ((Φ.inv.f 0).hom twoForward)) = 2 ∧
    sourceProbe (sourceProjection.hom ((Φ.inv.f 0).hom twoForward)) = 1 ∧
    sourceProjection.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 0 twoForward) = 0 ∧
    sourceProjectionZero.hom (homTensorFiniteFactorInversePiece ℤ U U U 0 1 twoForward) = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [two_inverse, map_add, map_smul, projection_zero_zero, projection_zero_minus,
      add_zero, zeroSourceProbe_unit]
  · rw [two_inverse, map_add, map_smul, projection_minus_zero, projection_minus_minus,
      smul_zero, zero_add]
    exact sourceProbe_unit
  · simp only [twoForward_eq, map_add, map_smul, piece_zero_zero, piece_zero_minus,
      add_zero, map_smul, projection_minus_zero, smul_zero]
  · simp only [twoForward_eq, map_add, map_smul, piece_one_zero, piece_one_minus,
      smul_zero, zero_add, projection_zero_minus]

end FiniteFactorNonzeroTests

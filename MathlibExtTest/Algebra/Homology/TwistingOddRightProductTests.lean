/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingHomComplexModule
import MathlibExt.Algebra.Homology.TwistingHomComplexModuleMap
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import MathlibExt.CategoryTheory.DGAlgebraCategoryModels
import MathlibExt.CategoryTheory.DGSource.DGCochainCategory
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A nonzero twisted differential with two distinct odd products

Over `ZMod 25`, let `V` have one free rank-one term in degrees zero, one and two,
and zero differential. Its enriched endomorphism algebra uses the actual
`eComp` multiplication. The degree-one Maurer–Cartan cochain raises by five at
both steps; its square vanishes because `5 * 5 = 0`.

An odd input raises by one and then by two. On the original degree-zero to
degree-two coordinate, its left and right convolution products read `-10` and
`-5`. Both are nonzero and distinct. The public twisted differential reads
`-15`, whereas changing the odd right-product sign gives `-5`. The actual
twisting Hom complex has the same nonzero differential readout.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex
open scoped TensorProduct ZeroObject

namespace MathlibExtTest.TwistingOddRightProduct

private abbrev R := ZMod 25
private abbrev M := ModuleCat.{0} R
private abbrev H := CochainComplex M ℤ
private abbrev Z : M := ModuleCat.of R R
private abbrev I : H := 𝟙_ H

local instance gradedTensor : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance tensorEmptyLeft : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance tensorEmptyRight : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance gradedTensorLeft : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance gradedTensorRight : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance gradedTensorFour : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private def level (i : ℤ) : M :=
  if i = 0 ∨ i = 1 ∨ i = 2 then Z else 0

private def V : H where
  X := level
  d := fun _ _ => 0
  shape := by intros; rfl
  d_comp_d' := by intros; simp

private lemma V_d_zero (i j : ℤ) : V.d i j = 0 := rfl

private lemma level_isZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    IsZero (V.X i) := by
  simpa only [V, level, h0, h1, h2, false_or, ite_false] using (isZero_zero M)

private abbrev A : H := MathlibExt.DGSource.dgHomComplex R V V

-- Reuse the actual Main End model, whose multiplication is the same native `eComp`.
private instance endMonoid : MonObj A :=
  (MathlibExt.CategoryTheory.DGAlgebraCategoryModels.endomorphismAlgebra (k := R) V).mon

private instance : ComonObj I := ComonObj.instTensorUnit H

private def scalar (a : R) : Z ⟶ Z :=
  ModuleCat.ofHom (a • LinearMap.id)

private def raising (a b : R) : A.X 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) (scalar a) 1 +
    HomComplex.Cochain.single (p := 1) (q := 2) (scalar b) 1

private def topRead : A.X 2 →+ R where
  toFun f := (f.v 0 2 (by decide)).hom (1 : R)
  map_zero' := by simp [HomComplex.Cochain.zero_v]
  map_add' := by intro f g; simp [HomComplex.Cochain.add_v]

private lemma topRead_injective : Function.Injective topRead := by
  intro f g h
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma coefficient_mul_tmul {p q : ℤ} (a : A.X p) (b : A.X q) :
    (MonObj.mul (X := A)).f (p + q)
        ((ιTensorObj A A p q (p + q) rfl).hom (a ⊗ₜ[R] b)) =
      MathlibExt.DGSource.dgComp R a b rfl := by
  -- `dgCompMap` is the tensor-summand inclusion followed by this same `eComp`.
  exact MathlibExt.DGSource.dgCompMap_tmul R rfl a b

private lemma product_read (a b c d : R) :
    topRead (MathlibExt.DGSource.dgComp R (raising a b) (raising c d) rfl) =
      -(a * d) := by
  change ((MathlibExt.DGSource.dgComp R (raising a b) (raising c d) rfl).v
    0 2 (by decide)).hom (1 : R) = _
  rw [MathlibExt.DGSource.dgComp_v R (raising a b) (raising c d) rfl 0 1 2 rfl rfl]
  simp [raising, HomComplex.Cochain.single, scalar, Int.negOnePow_one,
    Units.neg_smul, ModuleCat.comp_apply, mul_comm]

private lemma end_delta_zero (n : ℤ) (f : A.X n) :
    MathlibExt.DGSource.dgDifferential R n f = 0 := by
  rw [MathlibExt.DGSource.dgDifferential_linearHomComplex]
  apply HomComplex.Cochain.ext
  intro i j hij
  rw [HomComplex.δ_v n (n + 1) rfl f i j hij (j - 1) (i + 1) rfl rfl]
  simp only [V_d_zero, comp_zero, zero_comp, smul_zero, add_zero,
    HomComplex.Cochain.zero_v]

private abbrev unitCoordinate : I.X 0 ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) 0 Z

private def pointMap {n : ℤ} (a : A.X n) : I.X 0 ⟶ A.X n :=
  ModuleCat.ofHom
    { toFun := fun r => r • a
      map_add' := fun r s => add_smul r s a
      map_smul' := fun r s => by simp only [smul_smul] <;> rfl }

private def point {n : ℤ} (a : A.X n) : HomComplex.Cochain I A n :=
  HomComplex.Cochain.single (p := 0) (q := n) (pointMap a) n

private def probe (n : ℤ) : HomComplex.Cochain I A n →+ A.X n where
  toFun f := (f.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : R))
  map_zero' := by simp
  map_add' := by intro f g; simp [HomComplex.Cochain.add_v]

private lemma probe_point {n : ℤ} (a : A.X n) : probe n (point a) = a := by
  simp [probe, point, HomComplex.Cochain.single, pointMap, unitCoordinate]

private lemma probe_injective (n : ℤ) : Function.Injective (probe n) := by
  intro f g h
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hj : j = n := by omega
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext_ring
    exact h
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ M) i hi).eq_of_src _ _

private lemma probe_delta {n : ℤ} (f : HomComplex.Cochain I A n) :
    probe (n + 1) (HomComplex.δ n (n + 1) f) =
      MathlibExt.DGSource.dgDifferential R n (probe n f) := by
  rw [probe, HomComplex.δ_v n (n + 1) rfl f 0 (n + 1) (zero_add _) n 1 (by omega) rfl]
  simp only [HomologicalComplex.single_obj_d, zero_comp, smul_zero, add_zero,
    ModuleCat.comp_apply] <;> rfl

private lemma delta_zero {n : ℤ} (f : HomComplex.Cochain I A n) :
    HomComplex.δ n (n + 1) f = 0 := by
  apply probe_injective (n + 1)
  rw [probe_delta, end_delta_zero, map_zero]

private lemma unit_comul_value :
    (ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : R)) =
      (ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : R) ⊗ₜ[R] unitCoordinate.inv.hom (1 : R)) := by
  rw [show ComonObj.comul (X := I) = (λ_ I).inv from rfl,
    HomologicalComplex.leftUnitor_inv_f, HomologicalComplex.leftUnitor'_inv]
  rfl

private lemma probe_conv {p q : ℤ} (f : HomComplex.Cochain I A p)
    (g : HomComplex.Cochain I A q) :
    probe (p + q) (conv f g) =
      MathlibExt.DGSource.dgComp R (probe p f) (probe q g) rfl := by
  have hTensor : ιTensorObj I I 0 0 0 rfl ≫
      (HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _) =
    (f.v 0 p (zero_add p) ⊗ₘ g.v 0 q (zero_add q)) ≫
      ιTensorObj A A p q (p + q) rfl := by
    rw [HomComplex.Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
    simp only [mul_zero, Int.negOnePow_zero, one_smul, zero_add]
  have hv := ConcreteCategory.congr_hom hTensor
    (unitCoordinate.inv.hom (1 : R) ⊗ₜ[R] unitCoordinate.inv.hom (1 : R))
  change ((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : R) ⊗ₜ[R] unitCoordinate.inv.hom (1 : R))) =
    (ιTensorObj A A p q (p + q) rfl).hom (probe p f ⊗ₜ[R] probe q g) at hv
  unfold conv
  rw [probe, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHom_v]
  change (MonObj.mul (X := A)).f (p + q)
    (((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : R)))) = _
  rw [unit_comul_value, hv]
  exact coefficient_mul_tmul (probe p f) (probe q g)

private abbrev tau : HomComplex.Cochain I A 1 := point (raising 5 5)
private abbrev oddInput : HomComplex.Cochain I A 1 := point (raising 1 2)
private def readout : HomComplex.Cochain I A 2 →+ R := topRead.comp (probe 2)

private lemma tau_square : conv tau tau = 0 := by
  apply probe_injective 2
  simp only [probe_conv, probe_point, map_zero]
  apply topRead_injective
  simpa only [product_read, map_zero] using (by decide : -(5 * 5 : R) = 0)

private lemma tau_isMC : HomComplex.δ 1 2 tau + conv tau tau = 0 := by
  rw [delta_zero, tau_square, add_zero]

private lemma left_read : readout (conv tau oddInput) = (-10 : R) := by
  change topRead (probe 2 (conv tau oddInput)) = _
  simpa only [probe_conv, probe_point, product_read] using
    (by ring : -(5 * 2 : R) = (-10 : R))

private lemma right_read : readout (conv oddInput tau) = (-5 : R) := by
  change topRead (probe 2 (conv oddInput tau)) = _
  simpa only [probe_conv, probe_point, product_read] using
    (by ring : -(1 * 5 : R) = (-5 : R))

private lemma odd_twisted :
    twistedDifferential tau oddInput = conv tau oddInput + conv oddInput tau := by
  change HomComplex.δ 1 2 oddInput + conv tau oddInput -
    (1 : ℤ).negOnePow • conv oddInput tau = _
  rw [delta_zero, Int.negOnePow_one, Units.neg_smul, one_smul,
    sub_neg_eq_add, zero_add]

private lemma twisted_read : readout (twistedDifferential tau oddInput) = (-15 : R) := by
  simpa only [odd_twisted, map_add, left_read, right_read] using
    (by ring : (-10 : R) + (-5 : R) = (-15 : R))

-- The Maurer–Cartan cochain and the odd input are both nonzero on their first step.
example : tau ≠ 0 := by
  change tau ≠ 0
  intro h
  have hv := congrArg
    (fun f : HomComplex.Cochain I A 1 => ((probe 1 f).v 0 1 rfl).hom (1 : R)) h
  have hz : (5 : R) = 0 := by
    simpa [tau, probe_point, raising, scalar, HomComplex.Cochain.single] using hv
  exact (by decide : (5 : R) ≠ 0) hz

example : oddInput ≠ 0 := by
  intro h
  have hv := congrArg
    (fun f : HomComplex.Cochain I A 1 => ((probe 1 f).v 0 1 rfl).hom (1 : R)) h
  have hz : (1 : R) = 0 := by
    simpa [oddInput, probe_point, raising, scalar, HomComplex.Cochain.single] using hv
  exact (by decide : (1 : R) ≠ 0) hz

example : readout (conv tau oddInput) = (-10 : R) := left_read
example : readout (conv oddInput tau) = (-5 : R) := right_read

example : readout (conv tau oddInput) ≠ 0 ∧
    readout (conv oddInput tau) ≠ 0 ∧
    readout (conv tau oddInput) ≠ readout (conv oddInput tau) := by
  rw [left_read, right_read]
  decide

-- This is the public twisted operator at the odd degree, rather than the ordinary Hom δ.
example : readout (twistedDifferential tau oddInput) = (-15 : R) := twisted_read

example : readout
    (((twistedHomComplexModule tau tau_isMC).d 1 2).hom oddInput) = (-15 : R) := by
  change readout (twistedDifferential tau oddInput) = _
  exact twisted_read

example : twistedDifferential tau oddInput ≠ 0 := by
  intro h
  have hv := congrArg readout h
  rw [twisted_read, map_zero] at hv
  exact (by decide : (-15 : R) ≠ 0) hv

-- Reversing the odd right-product sign changes the readout, as does omitting either product.
example : readout
    (HomComplex.δ 1 2 oddInput + conv tau oddInput - conv oddInput tau) =
      (-5 : R) := by
  simpa only [delta_zero, zero_add, map_sub, left_read, right_read] using
    (by ring : (-10 : R) - (-5 : R) = (-5 : R))

example : readout (twistedDifferential tau oddInput) ≠
    readout (HomComplex.δ 1 2 oddInput + conv tau oddInput - conv oddInput tau) := by
  rw [twisted_read, delta_zero, zero_add, map_sub, left_read, right_read]
  decide

example : readout (twistedDifferential tau oddInput) ≠ readout (conv tau oddInput) ∧
    readout (twistedDifferential tau oddInput) ≠ readout (conv oddInput tau) := by
  rw [twisted_read, left_read, right_read]
  decide


/-! Actual diagonal algebra transport of the same nonzero odd twisting example. -/

private def diagonalProduct : LimitCone (pair (Mon.mk A) (Mon.mk A)) :=
  let F := pair (Mon.mk A) (Mon.mk A)
  let c₀ : BinaryFan A A := BinaryFan.mk (prod.fst : A ⨯ A ⟶ A) prod.snd
  let e := pairComp (Mon.mk A) (Mon.mk A) (Mon.forget H)
  let c : Cone (F ⋙ Mon.forget H) := (Cone.postcompose e.inv).obj c₀
  let hc : IsLimit c := (IsLimit.postcomposeInvEquiv e c₀).symm (prodIsProd A A)
  ⟨Mon.limitCone F c hc, Mon.limitConeIsLimit F c hc⟩

private abbrev B : H := diagonalProduct.cone.pt.X
private instance diagonalProductMonoid : MonObj B := diagonalProduct.cone.pt.mon

private abbrev diagonalMon : Mon.mk A ⟶ diagonalProduct.cone.pt :=
  diagonalProduct.isLimit.lift (BinaryFan.mk (𝟙 (Mon.mk A)) (𝟙 (Mon.mk A)))
private abbrev diagonal : A ⟶ B := diagonalMon.hom
private instance diagonalMonoidMap : IsMonHom diagonal := diagonalMon.isMonHom_hom
private abbrev diagonalFirstMon : diagonalProduct.cone.pt ⟶ Mon.mk A :=
  diagonalProduct.cone.π.app ⟨WalkingPair.left⟩
private abbrev diagonalFirst : B ⟶ A := diagonalFirstMon.hom
private instance diagonalFirstMonoidMap : IsMonHom diagonalFirst :=
  diagonalFirstMon.isMonHom_hom

private lemma diagonal_first : diagonal ≫ diagonalFirst = 𝟙 A := by
  have h : diagonalMon ≫ diagonalFirstMon = 𝟙 (Mon.mk A) :=
    diagonalProduct.isLimit.fac
      (BinaryFan.mk (𝟙 (Mon.mk A)) (𝟙 (Mon.mk A))) ⟨WalkingPair.left⟩
  exact congrArg (fun f : Mon.mk A ⟶ Mon.mk A => f.hom) h

private abbrev diagonalTau : HomComplex.Cochain I B 1 :=
  HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal tau
private lemma diagonalTau_MC : HomComplex.δ 1 (1 + 1) diagonalTau +
    conv diagonalTau diagonalTau = 0 := by
  change HomComplex.δ 1 (1 + 1)
      (HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal tau) +
    conv (HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal tau)
      (HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal tau) = 0
  rw [sourceTargetMap_curvature]
  simp only [tau_isMC, map_zero]

private abbrev diagonalX : H := twistedHomComplexModule tau tau_isMC
private abbrev diagonalY : H := twistedHomComplexModule diagonalTau diagonalTau_MC
private def diagonalF : diagonalX ⟶ diagonalY :=
  twistedHomComplexModuleMap tau tau_isMC (𝟙 I) diagonal

private lemma diagonal_first_cochain {n : ℤ} (f : HomComplex.Cochain I A n) :
    (HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal f).comp
        (HomComplex.Cochain.ofHom diagonalFirst) (add_zero n) = f := by
  simp only [HomComplex.Cochain.sourceTargetMap_apply, HomComplex.Cochain.id_comp]
  rw [HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, diagonal_first, HomComplex.Cochain.comp_id]

private def diagonalRead (f : HomComplex.Cochain I B 2) : R :=
  readout (f.comp (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 2))

private lemma diagonal_source_read :
    diagonalRead ((diagonalF.f 2).hom ((diagonalX.d 1 2).hom oddInput)) = (-15 : R) := by
  change readout
    ((HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal
      (twistedDifferential tau oddInput)).comp
        (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 2)) = _
  rw [diagonal_first_cochain]
  exact twisted_read

private lemma diagonal_target_read :
    diagonalRead ((diagonalY.d 1 2).hom ((diagonalF.f 1).hom oddInput)) = (-15 : R) := by
  have h := ConcreteCategory.congr_hom (diagonalF.comm 1 2) oddInput
  change (diagonalY.d 1 2).hom ((diagonalF.f 1).hom oddInput) =
    (diagonalF.f 2).hom ((diagonalX.d 1 2).hom oddInput) at h
  rw [h]
  exact diagonal_source_read

/-- The actual diagonal transport retains the original odd input under the first projection. -/
example : ((diagonalF.f 1).hom oddInput).comp
    (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 1) = oddInput := by
  exact diagonal_first_cochain oddInput

/-- The transported input is nonzero, with no assumed injectivity of the complex map. -/
example : (diagonalF.f 1).hom oddInput ≠ 0 := by
  intro h
  have hc := diagonal_first_cochain oddInput
  change ((diagonalF.f 1).hom oddInput).comp
    (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 1) = oddInput at hc
  rw [h, HomComplex.Cochain.zero_comp] at hc
  have ho : oddInput ≠ 0 := by
    intro hz
    have hv := congrArg
      (fun f : HomComplex.Cochain I A 1 => ((probe 1 f).v 0 1 rfl).hom (1 : R)) hz
    have hr : (1 : R) = 0 := by
      simpa [oddInput, probe_point, raising, scalar, HomComplex.Cochain.single] using hv
    exact (by decide : (1 : R) ≠ 0) hr
  exact ho hc.symm

/-- Both actual R-module differential routes have the original nonzero readout. -/
example : diagonalF.f 1 ≫ diagonalY.d 1 2 = diagonalX.d 1 2 ≫ diagonalF.f 2 ∧
    diagonalRead ((diagonalF.f 2).hom ((diagonalX.d 1 2).hom oddInput)) = (-15 : R) ∧
    diagonalRead ((diagonalY.d 1 2).hom ((diagonalF.f 1).hom oddInput)) = (-15 : R) :=
  ⟨diagonalF.comm 1 2, diagonal_source_read, diagonal_target_read⟩

/-- R-linear source transport doubles the same nonzero differential to -30 in ZMod25. -/
example : diagonalRead ((diagonalF.f 2).hom
    ((2 : R) • (diagonalX.d 1 2).hom oddInput)) = (-30 : R) := by
  change readout
    ((HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal
      ((2 : R) • twistedDifferential tau oddInput)).comp
        (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 2)) = _
  rw [diagonal_first_cochain]
  simpa only [two_smul, map_add, twisted_read] using
    (by ring : (-15 : R) + (-15 : R) = (-30 : R))

/-- The target route on the doubled odd input has the same -30 readout. -/
example : diagonalRead ((diagonalY.d 1 2).hom
    ((diagonalF.f 1).hom ((2 : R) • oddInput))) = (-30 : R) := by
  have h := ConcreteCategory.congr_hom (diagonalF.comm 1 2) ((2 : R) • oddInput)
  change (diagonalY.d 1 2).hom ((diagonalF.f 1).hom ((2 : R) • oddInput)) =
    (diagonalF.f 2).hom ((diagonalX.d 1 2).hom ((2 : R) • oddInput)) at h
  rw [h]
  change readout
    ((HomComplex.Cochain.sourceTargetMap (𝟙 I) diagonal
      (twistedDifferential tau ((2 : R) • oddInput))).comp
        (HomComplex.Cochain.ofHom diagonalFirst) (add_zero 2)) = _
  rw [diagonal_first_cochain, twistedDifferential_smul]
  simpa only [two_smul, map_add, twisted_read] using
    (by ring : (-15 : R) + (-15 : R) = (-30 : R))

end MathlibExtTest.TwistingOddRightProduct

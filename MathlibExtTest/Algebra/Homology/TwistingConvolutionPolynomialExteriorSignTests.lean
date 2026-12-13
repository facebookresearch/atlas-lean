/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionMapHomotopy
import MathlibExt.CategoryTheory.DGSource.DGCochainCategory
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Tactic

/-!
# Odd convolution on polynomial exterior forms

The complex of forms has terms `ℤ[y]`, `ℤ[y] x ⊕ ℤ[y] z`, and `ℤ[y] xz`.
Its differential sends `p` to `p' z` and `a x + b z` to `-a' xz`.
Left multiplication by `x`, `y`, `z`, and `xz` gives a faithful regular
realization of `ℤ[y] ⊗ Λ(x,z)` in the canonical enriched endomorphism DGA.
The native enriched composition supplies the Koszul interchange sign.

The unit-source cochains `f=x` and `g=y` satisfy `δf=0`, `δg=z`, and
`f⋆δg=xz≠0`. The actual convolution Leibniz law has readout `δ(xy)=-xz`.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex
open scoped TensorProduct

namespace MathlibExtTest.TwistingConvolutionPolynomialExteriorSign

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev P := Polynomial ℤ
private abbrev I : H := 𝟙_ H

local instance : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private def level (i : ℤ) : M :=
  if i = 0 then ModuleCat.of ℤ P else
    if i = 1 then ModuleCat.of ℤ (P × P) else
      if i = 2 then ModuleCat.of ℤ P else 0

private def dZero : ModuleCat.of ℤ P ⟶ ModuleCat.of ℤ (P × P) :=
  ModuleCat.ofHom ((0 : P →ₗ[ℤ] P).prod Polynomial.derivative)
private def dOne : ModuleCat.of ℤ (P × P) ⟶ ModuleCat.of ℤ P :=
  ModuleCat.ofHom (-Polynomial.derivative.comp (LinearMap.fst ℤ P P))

private def differential (i : ℤ) : level i ⟶ level (i + 1) := by
  by_cases h0 : i = 0
  · subst i
    exact dZero
  · by_cases h1 : i = 1
    · subst i
      exact dOne
    · exact 0

private abbrev V : H := CochainComplex.of level differential (by
  intro i
  by_cases h0 : i = 0
  · subst i
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [differential, dZero, dOne]
  · by_cases h1 : i = 1
    · subst i
      simp [differential]
    · simp [differential, h0, h1])

private lemma d_zero : V.d 0 1 = dZero := by
  simpa [differential] using CochainComplex.of_d level differential (0 : ℤ)
private lemma d_one : V.d 1 2 = dOne := by
  simpa [differential] using CochainComplex.of_d level differential (1 : ℤ)
private lemma level_isZero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) (h2 : i ≠ 2) :
    IsZero (V.X i) := by
  change IsZero (level i)
  simpa only [level, if_neg h0, if_neg h1, if_neg h2] using isZero_zero M

private def xZero : V.X 0 ⟶ V.X 1 :=
  ModuleCat.ofHom ((LinearMap.id : P →ₗ[ℤ] P).prod 0)
private def xOne : V.X 1 ⟶ V.X 2 := ModuleCat.ofHom (LinearMap.snd ℤ P P)
private def zZero : V.X 0 ⟶ V.X 1 :=
  ModuleCat.ofHom ((0 : P →ₗ[ℤ] P).prod LinearMap.id)
private def zOne : V.X 1 ⟶ V.X 2 := ModuleCat.ofHom (-LinearMap.fst ℤ P P)

private def x : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) xZero 1 +
    HomComplex.Cochain.single (p := 1) (q := 2) xOne 1
private def z : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) zZero 1 +
    HomComplex.Cochain.single (p := 1) (q := 2) zOne 1
private def xz : HomComplex.Cochain V V 2 :=
  HomComplex.Cochain.single (p := 0) (q := 2) (𝟙 (ModuleCat.of ℤ P)) 2

private def multiplyBy (p : P) : P →ₗ[ℤ] P :=
  ({ toFun := fun q => p * q
     map_zero' := mul_zero _
     map_add' := mul_add _ } : P →+ P).toIntLinearMap
private def regularZeroComponent (p : P) (i : ℤ) : V.X i ⟶ V.X i := by
  by_cases h0 : i = 0
  · subst i
    exact ModuleCat.ofHom (multiplyBy p)
  · by_cases h1 : i = 1
    · subst i
      exact ModuleCat.ofHom ((multiplyBy p).prodMap (multiplyBy p))
    · by_cases h2 : i = 2
      · subst i
        exact ModuleCat.ofHom (multiplyBy p)
      · exact 0
private def regularZero (p : P) : HomComplex.Cochain V V 0 :=
  HomComplex.Cochain.ofHoms (regularZeroComponent p)
private def regularOne (a b : P) : HomComplex.Cochain V V 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1)
      (ModuleCat.ofHom ((multiplyBy a).prod (multiplyBy b))) 1 +
    HomComplex.Cochain.single (p := 1) (q := 2)
      (ModuleCat.ofHom ((multiplyBy a).comp (LinearMap.snd ℤ P P) -
        (multiplyBy b).comp (LinearMap.fst ℤ P P))) 1
private def regularTwo (c : P) : HomComplex.Cochain V V 2 :=
  HomComplex.Cochain.single (p := 0) (q := 2) (ModuleCat.ofHom (multiplyBy c)) 2

private lemma regularZero_unit (p : P) : (regularZero p).v 0 0 (by decide) (1 : P) = p := by
  simp [regularZero, regularZeroComponent, HomComplex.Cochain.ofHoms, multiplyBy]
private lemma regularOne_unit (a b : P) : (regularOne a b).v 0 1 (by decide) (1 : P) = (a, b) := by
  simp [regularOne, HomComplex.Cochain.single, multiplyBy]
private lemma regularTwo_unit (c : P) : (regularTwo c).v 0 2 (by decide) (1 : P) = c := by
  simp [regularTwo, HomComplex.Cochain.single, multiplyBy]

private lemma regularZero_injective : Function.Injective regularZero := by
  intro p q h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 0 (by decide)) (1 : P)
  simpa only [regularZero_unit] using hv
private lemma regularOne_injective :
    Function.Injective (fun ab : P × P => regularOne ab.1 ab.2) := by
  intro ab cd h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 1 (by decide)) (1 : P)
  simpa only [regularOne_unit] using hv
private lemma regularTwo_injective : Function.Injective regularTwo := by
  intro c d h
  have hv := ConcreteCategory.congr_hom (HomComplex.Cochain.congr_v h 0 2 (by decide)) (1 : P)
  simpa only [regularTwo_unit] using hv

private lemma regularOne_product (a b c d : P) :
    MathlibExt.DGSource.dgComp ℤ (regularOne a b) (regularOne c d) rfl =
      regularTwo (a * d - b * c) := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    rw [MathlibExt.DGSource.dgComp_v ℤ (regularOne a b) (regularOne c d) rfl 0 1 2 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [regularOne, regularTwo, HomComplex.Cochain.single, multiplyBy] <;> ring
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private def timesY : P →ₗ[ℤ] P :=
  ({ toFun := fun p => Polynomial.X * p
     map_zero' := mul_zero _
     map_add' := mul_add _ } : P →+ P).toIntLinearMap
private def yComponent (i : ℤ) : V.X i ⟶ V.X i := by
  by_cases h0 : i = 0
  · subst i
    exact ModuleCat.ofHom timesY
  · by_cases h1 : i = 1
    · subst i
      exact ModuleCat.ofHom (timesY.prodMap timesY)
    · by_cases h2 : i = 2
      · subst i
        exact ModuleCat.ofHom timesY
      · exact 0
private def y : HomComplex.Cochain V V 0 := HomComplex.Cochain.ofHoms yComponent

private lemma dx : HomComplex.δ 1 2 x = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    rw [HomComplex.δ_v 1 2 rfl x 0 2 (by decide) 1 1 rfl rfl, d_zero, d_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [x, HomComplex.Cochain.single, xZero, xOne, dZero, dOne]
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma dz : HomComplex.δ 1 2 z = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    rw [HomComplex.δ_v 1 2 rfl z 0 2 (by decide) 1 1 rfl rfl, d_zero, d_one]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [z, HomComplex.Cochain.single, zZero, zOne, dZero, dOne]
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma dy : HomComplex.δ 0 1 y = z := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 1 := by omega
    subst j
    rw [HomComplex.δ_v 0 1 rfl y 0 1 (by decide) 0 1 rfl rfl, d_zero]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [y, HomComplex.Cochain.ofHoms, yComponent, timesY, z,
      HomComplex.Cochain.single, zZero, dZero, Polynomial.derivative_mul]
  · by_cases h1 : i = 1
    · subst i
      have hj : j = 2 := by omega
      subst j
      rw [HomComplex.δ_v 0 1 rfl y 1 2 (by decide) 1 2 rfl rfl, d_one]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      simp [y, HomComplex.Cochain.ofHoms, yComponent, timesY, z,
        HomComplex.Cochain.single, zOne, dOne, Polynomial.derivative_mul] <;> ring
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private abbrev A : H := MathlibExt.DGSource.dgHomComplex ℤ V V
private instance : MonObj A where
  one := eId H V
  mul := eComp H V V V
  one_mul := by
    apply (cancel_epi (λ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_id_comp H V V
  mul_one := by
    apply (cancel_epi (ρ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_comp_id H V V
  mul_assoc := (e_assoc' H V V V V).symm
private instance : ComonObj I := ComonObj.instTensorUnit H

private lemma product_x_z : MathlibExt.DGSource.dgComp ℤ x z rfl = xz := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 2 := by omega
    subst j
    rw [MathlibExt.DGSource.dgComp_v ℤ x z rfl 0 1 2 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [x, z, xz, HomComplex.Cochain.single, xZero, zOne]
  · by_cases h1 : i = 1
    · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
      exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private abbrev unitCoordinate : I.X 0 ≅ ModuleCat.of ℤ ℤ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ ℤ)
private def pointMap {n : ℤ} (a : A.X n) : I.X 0 ⟶ A.X n :=
  ModuleCat.ofHom
    { toFun := fun r => r • a
      map_add' := fun r s => add_smul r s a
      map_smul' := fun r s => by simp only [smul_smul] <;> rfl }
private def point {n : ℤ} (a : A.X n) : HomComplex.Cochain I A n :=
  HomComplex.Cochain.single (p := 0) (q := n) (pointMap a) n
private def probe (n : ℤ) : HomComplex.Cochain I A n →ₗ[ℤ] A.X n :=
  ({ toFun := fun f => (f.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ))
     map_zero' := by simp
     map_add' := by intro f g; simp [HomComplex.Cochain.add_v] } :
    HomComplex.Cochain I A n →+ A.X n).toIntLinearMap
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
      MathlibExt.DGSource.dgDifferential ℤ n (probe n f) := by
  rw [probe, HomComplex.δ_v n (n + 1) rfl f 0 (n + 1) (zero_add _) n 1 (by omega) rfl]
  simp only [HomologicalComplex.single_obj_d, zero_comp, smul_zero, add_zero,
    ModuleCat.comp_apply] <;> rfl

private lemma unit_comul_value :
    (ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : ℤ)) =
      (ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ)) := by
  rw [show ComonObj.comul (X := I) = (λ_ I).inv from rfl,
    HomologicalComplex.leftUnitor_inv_f, HomologicalComplex.leftUnitor'_inv]
  rfl

private lemma probe_conv {p q : ℤ} (f : HomComplex.Cochain I A p)
    (g : HomComplex.Cochain I A q) :
    probe (p + q) (conv f g) = MathlibExt.DGSource.dgComp ℤ (probe p f) (probe q g) rfl := by
  have hTensor : ιTensorObj I I 0 0 0 rfl ≫
      (HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _) =
    (f.v 0 p (zero_add p) ⊗ₘ g.v 0 q (zero_add q)) ≫ ιTensorObj A A p q (p + q) rfl := by
    rw [HomComplex.Cochain.tensor_v, HomologicalComplex.ι_mapBifunctorDesc]
    simp only [mul_zero, Int.negOnePow_zero, one_smul, zero_add]
  have hv := ConcreteCategory.congr_hom hTensor
    (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ))
  change ((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ιTensorObj I I 0 0 0 rfl).hom
        (unitCoordinate.inv.hom (1 : ℤ) ⊗ₜ[ℤ] unitCoordinate.inv.hom (1 : ℤ))) =
    (ιTensorObj A A p q (p + q) rfl).hom (probe p f ⊗ₜ[ℤ] probe q g) at hv
  unfold conv
  rw [probe, HomComplex.Cochain.comp_zero_cochain_v,
    HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.ofHom_v]
  change (MonObj.mul (X := A)).f (p + q)
    (((HomComplex.Cochain.tensor f g).v 0 (p + q) (zero_add _)).hom
      ((ComonObj.comul (X := I)).f 0 (unitCoordinate.inv.hom (1 : ℤ)))) = _
  rw [unit_comul_value, hv]
  exact MathlibExt.DGSource.dgCompMap_tmul ℤ rfl (probe p f) (probe q g)

private abbrev f : HomComplex.Cochain I A 1 := point x
private abbrev g : HomComplex.Cochain I A 0 := point y
private lemma delta_f : HomComplex.δ 1 2 f = 0 := by
  apply probe_injective 2
  rw [probe_delta, probe_point, MathlibExt.DGSource.dgDifferential_linearHomComplex, dx, map_zero]
private lemma delta_g : HomComplex.δ 0 1 g = point z := by
  apply probe_injective 1
  rw [probe_delta, probe_point, MathlibExt.DGSource.dgDifferential_linearHomComplex,
    dy, probe_point]

private def topRead : A.X 2 →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ 0).comp
    (MathlibExt.DGSource.cochainEval ℤ (show V.X 0 from (1 : P)) 2 2 rfl)
private lemma topRead_xz : topRead xz = 1 := by
  simp [topRead, MathlibExt.DGSource.cochainEval, xz, HomComplex.Cochain.single]

example : HomComplex.δ 1 2 f = 0 := delta_f
example : HomComplex.δ 0 1 g = point z := delta_g
example : topRead (probe 2 (conv f (HomComplex.δ 0 1 g))) = 1 := by
  rw [delta_g, probe_conv, probe_point, probe_point, product_x_z, topRead_xz]

private lemma signed_readback : topRead (probe 2 (HomComplex.δ 1 2 (conv f g))) = -1 := by
  have h := CochainComplex.conv_leibniz f g
  change HomComplex.δ 1 2 (conv f g) = conv (HomComplex.δ 1 2 f) g +
    (1 : ℤ).negOnePow • conv f (HomComplex.δ 0 1 g) at h
  rw [delta_f, delta_g, CochainComplex.conv_zero_left, zero_add,
    Int.negOnePow_one, Units.neg_smul, one_smul] at h
  rw [h, map_neg, map_neg, probe_conv, probe_point, probe_point, product_x_z, topRead_xz]

example : topRead (probe 2 (HomComplex.δ 1 2 (conv f g))) = -1 := signed_readback
example : HomComplex.δ 1 2 (conv f g) ≠ 0 := by
  intro h
  have hv := signed_readback
  rw [h, map_zero, map_zero] at hv
  norm_num at hv
example : HomComplex.δ 1 2 (conv f g) ≠ conv f (HomComplex.δ 0 1 g) := by
  intro h
  have hv := signed_readback
  rw [h, delta_g, probe_conv, probe_point, probe_point, product_x_z, topRead_xz] at hv
  norm_num at hv


/-!
## Transport of the nonzero odd curvature

The same polynomial exterior cochain τ=x⋆y has square zero and curvature
with coefficient -1. Actual coefficient complex maps multiply by2 and3;
their transport composes to multiplication by6 and retains the signed
differential. Scalar2 is a plain complex map: the convolution of two
transported cochains reads4, while transporting their convolution reads2.
-/

open HomComplex.Cochain

private abbrev tau : HomComplex.Cochain I A 1 := conv f g
private def scaleMap (a : ℤ) : A ⟶ A := a • 𝟙 A
private def mapped {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :=
  sourceTargetMap (𝟙 I) (scaleMap a) h

private lemma product_x_y :
    MathlibExt.DGSource.dgComp ℤ x y rfl = regularOne Polynomial.X 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases h0 : i = 0
  · subst i
    have hj : j = 1 := by omega
    subst j
    rw [MathlibExt.DGSource.dgComp_v ℤ x y rfl 0 1 1 rfl rfl]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro p
    simp [x, y, xZero, yComponent, regularOne, HomComplex.Cochain.single,
      timesY, multiplyBy]
  · by_cases h1 : i = 1
    · subst i
      have hj : j = 2 := by omega
      subst j
      rw [MathlibExt.DGSource.dgComp_v ℤ x y rfl 1 2 2 rfl rfl]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro p
      simp [x, y, xOne, yComponent, regularOne, HomComplex.Cochain.single,
        timesY, multiplyBy]
    · by_cases h2 : i = 2
      · have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 2 := by omega
        exact (level_isZero j hj.1 hj.2.1 hj.2.2).eq_of_tgt _ _
      · exact (level_isZero i h0 h1 h2).eq_of_src _ _

private lemma probe_tau : probe 1 tau = regularOne Polynomial.X 0 := by
  rw [tau, probe_conv, probe_point, probe_point, product_x_y]

private lemma tau_square : conv tau tau = 0 := by
  apply probe_injective 2
  rw [probe_conv, probe_tau, probe_tau, regularOne_product]
  simp [regularTwo, multiplyBy, HomComplex.Cochain.single]

private lemma curvature_read :
    topRead (probe 2 (HomComplex.δ 1 2 tau + conv tau tau)) = -1 := by
  rw [tau_square, add_zero]
  exact signed_readback

private lemma mapped_scalar {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :
    mapped a h = a • h := by
  apply HomComplex.Cochain.ext
  intro i j hij
  simp only [mapped, sourceTargetMap_v, scaleMap, HomologicalComplex.id_f,
    HomologicalComplex.zsmul_f_apply, Category.id_comp, Preadditive.comp_zsmul,
    Category.comp_id, HomComplex.Cochain.smul_v]

private lemma scaleMap_comp : scaleMap 2 ≫ scaleMap 3 = scaleMap 6 := by
  simp only [scaleMap, Preadditive.zsmul_comp, Preadditive.comp_zsmul,
    Category.id_comp, smul_smul]

private lemma mapped_comp {n : ℤ} (h : HomComplex.Cochain I A n) :
    mapped 3 (mapped 2 h) = mapped 6 h := by
  have hc := congrArg (fun k : HomComplex.Cochain I A n →+ HomComplex.Cochain I A n => k h)
    (sourceTargetMap_comp (n := n) (𝟙 I) (scaleMap 2) (𝟙 I) (scaleMap 3))
  simpa only [mapped, AddMonoidHom.comp_apply, Category.id_comp, scaleMap_comp] using hc

private lemma mapped_delta_read (a : ℤ) :
    topRead (probe 2 (HomComplex.δ 1 2 (mapped a tau))) = -a := by
  change topRead (probe 2 (HomComplex.δ 1 2 (sourceTargetMap (𝟙 I) (scaleMap a) tau))) = _
  rw [← sourceTargetMap_δ]
  change topRead (probe 2 (mapped a (HomComplex.δ 1 2 tau))) = _
  rw [mapped_scalar, map_zsmul, map_zsmul, signed_readback]
  simp

private lemma mapped_two_square : conv (mapped 2 tau) (mapped 2 tau) = 0 := by
  simp only [mapped_scalar, two_smul ℤ, conv_add_left, conv_add_right, tau_square, add_zero]

private lemma negative_square : conv (-tau) (-tau) = 0 := by
  have hl : conv (-tau) tau = 0 := by
    have h := conv_add_left tau (-tau) tau
    simpa only [add_neg_cancel, conv_zero_left, tau_square, zero_add] using h.symm
  have h := conv_add_right (-tau) tau (-tau)
  simpa only [add_neg_cancel, conv_zero_right, hl, zero_add] using h.symm

private lemma mapped_product_read :
    topRead (probe 2 (mapped 2 (conv f (HomComplex.δ 0 1 g)))) = 2 := by
  norm_num only [mapped_scalar, map_zsmul, delta_g, probe_conv, probe_point,
    product_x_z, topRead_xz]

private lemma product_mapped_read :
    topRead (probe 2 (conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)))) = 4 := by
  simp only [mapped_scalar, two_smul ℤ, conv_add_left, conv_add_right, map_add]
  have h : topRead (probe 2 (conv f (HomComplex.δ 0 1 g))) = 1 := by
    rw [delta_g, probe_conv, probe_point, probe_point, product_x_z, topRead_xz]
  norm_num [h]

example : topRead (probe 2 (HomComplex.δ 1 2 tau + conv tau tau)) = -1 := curvature_read

example : HomComplex.δ 1 2 tau + conv tau tau ≠ 0 := by
  intro h
  have hv := curvature_read
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped 2 tau) +
    conv (mapped 2 tau) (mapped 2 tau))) = -2 := by
  rw [mapped_two_square, add_zero]
  exact mapped_delta_read 2

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped 3 (mapped 2 tau)))) = -6 := by
  rw [mapped_comp]
  exact mapped_delta_read 6

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped (-1) tau) +
    conv (mapped (-1) tau) (mapped (-1) tau))) = 1 := by
  have hs : conv (mapped (-1) tau) (mapped (-1) tau) = 0 := by
    simpa only [mapped_scalar, neg_smul, one_smul] using negative_square
  norm_num only [hs, add_zero, mapped_delta_read]

example : mapped 1 tau = tau := by simp only [mapped_scalar, one_smul]
example : mapped 0 tau = 0 := by simp only [mapped_scalar, zero_smul]
example : topRead (probe 2 (mapped 2 (conv f (HomComplex.δ 0 1 g)))) = 2 := mapped_product_read
example : topRead (probe 2 (conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)))) = 4 :=
  product_mapped_read

example : conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)) ≠
    mapped 2 (conv f (HomComplex.δ 0 1 g)) := by
  intro h
  have hv := congrArg (fun q => topRead (probe 2 q)) h
  rw [product_mapped_read, mapped_product_read] at hv
  norm_num at hv


/-!
## The integer quadratic defect on the original odd product

The nonzero product x⋆δy reads1. Scalar coefficient maps therefore have
literal defect a*a-a: the maps2,3 and their composite6 read2,6 and30.
The composition formula separates30 into24+6 using the actual transported
factors and transported first defect. On the same odd τ=x⋆y, square zero
kills the quadratic term, while curvature still has nonzero readout−2.
-/

private def productDefect (a : ℤ) : HomComplex.Cochain I A 2 :=
  coefficientConvolutionDefect (scaleMap a) f (HomComplex.δ 0 1 g)

private lemma productDefect_read (a : ℤ) :
    topRead (probe 2 (productDefect a)) = a * a - a := by
  have h : topRead (probe 2 (conv f (HomComplex.δ 0 1 g))) = 1 := by
    rw [delta_g, probe_conv, probe_point, probe_point, product_x_z, topRead_xz]
  simp only [productDefect, scaleMap, coefficientConvolutionDefect_intScalar,
    map_zsmul, h, smul_eq_mul, mul_one]

private lemma productDefect_comp :
    productDefect 6 =
      coefficientConvolutionDefect (scaleMap 3) (mapped 2 f)
          (mapped 2 (HomComplex.δ 0 1 g)) + mapped 3 (productDefect 2) := by
  have h := coefficientConvolutionDefect_comp (scaleMap 2) (scaleMap 3) f
    (HomComplex.δ 0 1 g)
  rw [scaleMap_comp] at h
  simpa only [productDefect, mapped] using h

private lemma secondDefect_read :
    topRead (probe 2 (coefficientConvolutionDefect (scaleMap 3) (mapped 2 f)
      (mapped 2 (HomComplex.δ 0 1 g)))) = 24 := by
  norm_num only [scaleMap, coefficientConvolutionDefect_intScalar,
    map_zsmul, product_mapped_read]

private lemma transportedFirstDefect_read :
    topRead (probe 2 (mapped 3 (productDefect 2))) = 6 := by
  norm_num only [mapped_scalar, map_zsmul, productDefect_read]

private lemma tauDefect_two_zero : coefficientConvolutionDefect (scaleMap 2) tau tau = 0 := by
  simp only [scaleMap, coefficientConvolutionDefect_intScalar, tau_square, smul_zero]

example : topRead (probe 2 (productDefect 2)) = 2 := by
  norm_num only [productDefect_read]

example : topRead (probe 2 (productDefect 3)) = 6 := by
  norm_num only [productDefect_read]

example : topRead (probe 2 (productDefect 6)) = 30 := by
  norm_num only [productDefect_read]

example : topRead (probe 2 (productDefect (-1))) = 2 := by
  norm_num only [productDefect_read]

example : productDefect 0 = 0 := by
  norm_num only [productDefect, scaleMap, coefficientConvolutionDefect_intScalar, zero_smul]

example : productDefect 1 = 0 := by
  norm_num only [productDefect, scaleMap, coefficientConvolutionDefect_intScalar, zero_smul]

example : productDefect 2 ≠ 0 := by
  intro h
  have hv := productDefect_read 2
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

example : topRead (probe 2 (productDefect 2)) = (4 : ℤ) - 2 := by
  have h : productDefect 2 = conv (mapped 2 f) (mapped 2 (HomComplex.δ 0 1 g)) -
      mapped 2 (conv f (HomComplex.δ 0 1 g)) := rfl
  rw [h, map_sub, map_sub, product_mapped_read, mapped_product_read]

example : topRead (probe 2 (coefficientConvolutionDefect (scaleMap 3) (mapped 2 f)
    (mapped 2 (HomComplex.δ 0 1 g)))) = 24 := secondDefect_read

example : topRead (probe 2 (mapped 3 (productDefect 2))) = 6 := transportedFirstDefect_read

example : topRead (probe 2 (productDefect 6)) = (24 : ℤ) + 6 := by
  rw [productDefect_comp, map_add, map_add, secondDefect_read, transportedFirstDefect_read]

example : topRead (probe 2 (productDefect 6)) =
    topRead (probe 2 (coefficientConvolutionDefect (scaleMap 3) (mapped 2 f)
      (mapped 2 (HomComplex.δ 0 1 g)))) + topRead (probe 2 (mapped 3 (productDefect 2))) := by
  rw [productDefect_comp, map_add, map_add]

example : coefficientConvolutionDefect (scaleMap 2) tau tau = 0 := tauDefect_two_zero

example : topRead (probe 2 (HomComplex.δ 1 2 (mapped 2 tau) +
    conv (mapped 2 tau) (mapped 2 tau))) = -2 := by
  have h := coefficientCurvature_defect (scaleMap 2) tau
  change HomComplex.δ 1 2 (mapped 2 tau) + conv (mapped 2 tau) (mapped 2 tau) =
    mapped 2 (HomComplex.δ 1 2 tau + conv tau tau) +
      coefficientConvolutionDefect (scaleMap 2) tau tau at h
  rw [tauDefect_two_zero, add_zero] at h
  norm_num only [h, mapped_scalar, map_zsmul, curvature_read]

example : coefficientConvolutionDefect (scaleMap 2) tau tau ≠ productDefect 2 := by
  rw [tauDefect_two_zero]
  intro h
  have hv := productDefect_read 2
  rw [← h, map_zero, map_zero] at hv
  norm_num at hv


/-!
## The nonclosed correction is observable

The degree-zero projection onto V.X0 gives h with nonzero δh. The existing
odd τ=x⋆y is not closed. For this perturbation, the curvature difference
reads0, its proposed boundary reads−1, and the retained correction reads1.
Thus the closed-input boundary formula cannot be applied to this τ.
-/

private abbrev projection : HomComplex.Cochain V V 0 :=
  HomComplex.Cochain.single (p := 0) (q := 0) (𝟙 (V.X 0)) 0
private abbrev homotopy : HomComplex.Cochain I A 0 := point projection
private abbrev dh : HomComplex.Cochain I A 1 := HomComplex.δ 0 1 homotopy
private abbrev perturbed : HomComplex.Cochain I A 1 := tau + dh
private abbrev witness : HomComplex.Cochain I A 1 :=
  conv homotopy tau - conv tau homotopy + conv homotopy dh
private abbrev correction : HomComplex.Cochain I A 2 :=
  -conv homotopy (HomComplex.δ 1 2 tau) + conv (HomComplex.δ 1 2 tau) homotopy
private abbrev curvatureDifference : HomComplex.Cochain I A 2 :=
  (HomComplex.δ 1 2 perturbed + conv perturbed perturbed) -
    (HomComplex.δ 1 2 tau + conv tau tau)

private lemma projection_d_zero : (HomComplex.δ 0 1 projection).v 0 1 rfl = dZero := by
  rw [HomComplex.δ_v 0 1 rfl projection 0 1 rfl 0 1 rfl rfl, d_zero]
  simp [projection, HomComplex.Cochain.single]
private lemma projection_d_one : (HomComplex.δ 0 1 projection).v 1 2 rfl = 0 := by
  rw [HomComplex.δ_v 0 1 rfl projection 1 2 rfl 1 2 rfl rfl, d_one]
  simp [projection, HomComplex.Cochain.single]
private lemma probe_dh : probe 1 dh = HomComplex.δ 0 1 projection := by
  rw [dh, probe_delta, probe_point, MathlibExt.DGSource.dgDifferential_linearHomComplex]
private lemma dh_unit_zero : ((probe 1 dh).v 0 1 rfl).hom (1 : P) = 0 := by
  rw [probe_dh, projection_d_zero]
  simp [dZero]
private lemma dh_last_zero : (probe 1 dh).v 1 2 rfl = 0 := by
  rw [probe_dh, projection_d_one]

private def degreeOneRead : A.X 1 →ₗ[ℤ] ℤ :=
  (Polynomial.lcoeff ℤ 0).comp ((LinearMap.snd ℤ P P).comp
    (MathlibExt.DGSource.cochainEval ℤ (show V.X 0 from Polynomial.X) 1 1 rfl))
private lemma dh_read : degreeOneRead (probe 1 dh) = 1 := by
  rw [probe_dh]
  change (Polynomial.lcoeff ℤ 0)
    (((HomComplex.δ 0 1 projection).v 0 1 rfl).hom Polynomial.X).2 = 1
  rw [projection_d_zero]
  simp [dZero]

private lemma oddProduct_right_zero (a b : HomComplex.Cochain I A 1)
    (hb : (probe 1 b).v 1 2 rfl = 0) : topRead (probe 2 (conv a b)) = 0 := by
  rw [probe_conv]
  change (Polynomial.lcoeff ℤ 0)
    (((MathlibExt.DGSource.dgComp ℤ (probe 1 a) (probe 1 b) rfl).v 0 2 rfl).hom 1) = 0
  rw [MathlibExt.DGSource.dgComp_v ℤ (probe 1 a) (probe 1 b) rfl 0 1 2 rfl rfl, hb]
  simp only [comp_zero, smul_zero, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero]
private lemma oddProduct_left_zero (a b : HomComplex.Cochain I A 1)
    (ha : ((probe 1 a).v 0 1 rfl).hom (1 : P) = 0) :
    topRead (probe 2 (conv a b)) = 0 := by
  rw [probe_conv]
  change (Polynomial.lcoeff ℤ 0)
    (((MathlibExt.DGSource.dgComp ℤ (probe 1 a) (probe 1 b) rfl).v 0 2 rfl).hom 1) = 0
  rw [MathlibExt.DGSource.dgComp_v ℤ (probe 1 a) (probe 1 b) rfl 0 1 2 rfl rfl]
  simp only [Int.mul_one, Int.negOnePow_one, Units.neg_smul, one_smul,
    ModuleCat.hom_neg, LinearMap.neg_apply, ModuleCat.comp_apply, ha, map_zero, neg_zero]

private lemma squarePerturbed_read : topRead (probe 2 (conv perturbed perturbed)) = 0 := by
  have hL := oddProduct_left_zero dh tau dh_unit_zero
  have hR := oddProduct_right_zero tau dh dh_last_zero
  have hD := oddProduct_left_zero dh dh dh_unit_zero
  simp only [perturbed, conv_add_left, conv_add_right, map_add, tau_square,
    map_zero, hL, hR, hD, add_zero]

private lemma curvatureDifference_read : topRead (probe 2 curvatureDifference) = 0 := by
  have h : curvatureDifference = conv perturbed perturbed := by
    simp only [curvatureDifference, perturbed, dh, HomComplex.δ_add, HomComplex.δ_δ,
      tau_square, add_zero]
    abel
  rw [h]
  exact squarePerturbed_read

private lemma projection_left_read (z : HomComplex.Cochain I A 2) :
    topRead (probe 2 (conv homotopy z)) = topRead (probe 2 z) := by
  rw [probe_conv, probe_point]
  change (Polynomial.lcoeff ℤ 0)
    (((MathlibExt.DGSource.dgComp ℤ projection (probe 2 z) rfl).v 0 2 rfl).hom 1) =
      (Polynomial.lcoeff ℤ 0) (((probe 2 z).v 0 2 rfl).hom 1)
  rw [MathlibExt.DGSource.dgComp_v ℤ projection (probe 2 z) rfl 0 0 2 rfl rfl]
  simp [projection, HomComplex.Cochain.single]
private lemma projection_right_read (z : HomComplex.Cochain I A 2) :
    topRead (probe 2 (conv z homotopy)) = 0 := by
  rw [probe_conv, probe_point]
  change (Polynomial.lcoeff ℤ 0)
    (((MathlibExt.DGSource.dgComp ℤ (probe 2 z) projection rfl).v 0 2 rfl).hom 1) = 0
  rw [MathlibExt.DGSource.dgComp_v ℤ (probe 2 z) projection rfl 0 2 2 rfl rfl]
  simp [projection, HomComplex.Cochain.single]

private lemma correction_read : topRead (probe 2 correction) = 1 := by
  norm_num only [correction, map_add, map_neg, projection_left_read,
    projection_right_read, signed_readback]
private lemma actual_boundary_equation :
    curvatureDifference = HomComplex.δ 1 2 witness + correction := by
  have h := oddCurvature_change_boundary tau homotopy
  simpa only [curvatureDifference, perturbed, witness, correction, dh,
    sub_eq_add_neg, add_assoc] using h
private lemma boundary_read : topRead (probe 2 (HomComplex.δ 1 2 witness)) = -1 := by
  have h := congrArg (fun z => topRead (probe 2 z)) actual_boundary_equation
  simp only [map_add, curvatureDifference_read, correction_read] at h
  omega

example : degreeOneRead (probe 1 dh) = 1 := dh_read
example : dh ≠ 0 := by
  intro h
  have hv := dh_read
  rw [h, map_zero, map_zero] at hv
  norm_num at hv
example : HomComplex.δ 1 2 tau ≠ 0 := by
  intro h
  have hv := signed_readback
  rw [h, map_zero, map_zero] at hv
  norm_num at hv

example : topRead (probe 2 curvatureDifference) = 0 := curvatureDifference_read
example : topRead (probe 2 correction) = 1 := correction_read
example : topRead (probe 2 (HomComplex.δ 1 2 witness)) = -1 := boundary_read
example : curvatureDifference = HomComplex.δ 1 2 witness + correction := actual_boundary_equation

example : curvatureDifference ≠ HomComplex.δ 1 2 witness := by
  intro h
  have hv := congrArg (fun z => topRead (probe 2 z)) h
  rw [curvatureDifference_read, boundary_read] at hv
  norm_num at hv

example : coefficientConvolutionDefect (scaleMap 2) perturbed perturbed -
    coefficientConvolutionDefect (scaleMap 2) tau tau =
      HomComplex.δ 1 2 (coefficientConvolutionDefect (scaleMap 2) homotopy tau -
        coefficientConvolutionDefect (scaleMap 2) tau homotopy +
          coefficientConvolutionDefect (scaleMap 2) homotopy dh) -
        coefficientConvolutionDefect (scaleMap 2) homotopy (HomComplex.δ 1 2 tau) +
          coefficientConvolutionDefect (scaleMap 2) (HomComplex.δ 1 2 tau) homotopy :=
  coefficientConvolutionDefect_odd_change_boundary (scaleMap 2) tau homotopy

private abbrev defectDifference : HomComplex.Cochain I A 2 :=
  coefficientConvolutionDefect (scaleMap 2) perturbed perturbed -
    coefficientConvolutionDefect (scaleMap 2) tau tau
private abbrev defectCorrection : HomComplex.Cochain I A 2 :=
  -coefficientConvolutionDefect (scaleMap 2) homotopy (HomComplex.δ 1 2 tau) +
    coefficientConvolutionDefect (scaleMap 2) (HomComplex.δ 1 2 tau) homotopy
private abbrev defectWitness : HomComplex.Cochain I A 1 :=
  coefficientConvolutionDefect (scaleMap 2) homotopy tau -
    coefficientConvolutionDefect (scaleMap 2) tau homotopy +
      coefficientConvolutionDefect (scaleMap 2) homotopy dh

private lemma defectDifference_read : topRead (probe 2 defectDifference) = 0 := by
  simp only [defectDifference, scaleMap, coefficientConvolutionDefect_intScalar,
    map_sub, map_zsmul, squarePerturbed_read, tau_square, map_zero, smul_zero, sub_self]
private lemma defectCorrection_read : topRead (probe 2 defectCorrection) = 2 := by
  norm_num only [defectCorrection, scaleMap, coefficientConvolutionDefect_intScalar,
    map_add, map_neg, map_zsmul, projection_left_read, projection_right_read, signed_readback]
private lemma defectBoundary_read :
    topRead (probe 2 (HomComplex.δ 1 2 defectWitness)) = -2 := by
  have h := coefficientConvolutionDefect_odd_change_boundary (scaleMap 2) tau homotopy
  have he : defectDifference = HomComplex.δ 1 2 defectWitness + defectCorrection := by
    simpa only [defectDifference, defectWitness, defectCorrection, perturbed, dh,
      sub_eq_add_neg, add_assoc] using h
  have hv := congrArg (fun z => topRead (probe 2 z)) he
  simp only [map_add, defectDifference_read, defectCorrection_read] at hv
  omega

example : topRead (probe 2 defectDifference) = 0 := defectDifference_read
example : topRead (probe 2 defectCorrection) = 2 := defectCorrection_read
example : topRead (probe 2 (HomComplex.δ 1 2 defectWitness)) = -2 := defectBoundary_read


/-!
## A genuine tensor-unit coalgebra source change

The source is J=I⊗I with the coalgebra structure transported by the canonical
unit isomorphism J≅I. Its source map and inverse are genuine coalgebra maps;
each source-map component is epic. The transported unit1⊗1 supplies an actual
evaluation, so the changed-source scalar defects still read2,6 and30.
The same native source map preserves the nonzero odd curvature readout−2.
No scalar multiplication is declared to be a coalgebra map.
-/

private abbrev J : H := I ⊗ I
private abbrev sourceIso : J ≅ I := λ_ I
private abbrev sourceMap : J ⟶ I := sourceIso.hom

local instance instUnitSourceCoalgebra : ComonObj I := ComonObj.instTensorUnit H
local instance instDoubledSourceCoalgebra : ComonObj J where
  counit := sourceIso.hom
  comul := sourceIso.inv ⊗ₘ sourceIso.inv
  counit_comul := by dsimp only [sourceIso, J]; monoidal_coherence
  comul_counit := by dsimp only [sourceIso, J]; monoidal_coherence
  comul_assoc := by dsimp only [sourceIso, J]; monoidal_coherence

local instance instCanonicalSourceComonMap : IsComonHom sourceMap where
  hom_counit := by
    change sourceIso.hom ≫ 𝟙 I = sourceIso.hom
    exact Category.comp_id _
  hom_comul := by
    change sourceIso.hom ≫ (λ_ I).inv =
      (sourceIso.inv ⊗ₘ sourceIso.inv) ≫ (sourceIso.hom ⊗ₘ sourceIso.hom)
    dsimp only [sourceIso, J]
    monoidal_coherence

local instance instCanonicalSourceInverseComonMap : IsComonHom sourceIso.inv := by
  infer_instance
local instance instCanonicalSourceMapIso : IsIso sourceMap := by infer_instance
local instance instCanonicalSourceMapComponentEpi (i : ℤ) : Epi (sourceMap.f i) := by
  infer_instance

private def sourceUnit : J.X 0 := sourceIso.inv.f 0 (unitCoordinate.inv.hom (1 : ℤ))

private lemma sourceUnit_image : sourceMap.f 0 sourceUnit =
    unitCoordinate.inv.hom (1 : ℤ) := by
  have h := HomologicalComplex.congr_hom sourceIso.inv_hom_id 0
  simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f] at h
  have hu := ConcreteCategory.congr_hom h (unitCoordinate.inv.hom (1 : ℤ))
  simpa only [sourceMap, sourceUnit, ModuleCat.comp_apply, ModuleCat.id_apply] using hu

private def changeSource {n : ℤ} (h : HomComplex.Cochain I A n) : HomComplex.Cochain J A n :=
  sourceTargetMap sourceMap (𝟙 A) h
private def fullSourceMap {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :
    HomComplex.Cochain J A n := sourceTargetMap sourceMap (scaleMap a) h
private abbrev sourceProbe (n : ℤ) : HomComplex.Cochain J A n →ₗ[ℤ] A.X n :=
  MathlibExt.DGSource.cochainEval ℤ sourceUnit n n (zero_add n)

private lemma sourceProbe_change {n : ℤ} (h : HomComplex.Cochain I A n) :
    sourceProbe n (changeSource h) = probe n h := by
  change ((sourceTargetMap sourceMap (𝟙 A) h).v 0 n (zero_add n)).hom sourceUnit =
    (h.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ))
  rw [sourceTargetMap_v, HomologicalComplex.id_f, Category.comp_id]
  simp only [ModuleCat.comp_apply, sourceUnit_image]

private lemma fullSourceMap_eq {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :
    fullSourceMap a h = changeSource (mapped a h) := by
  have hc := congrArg (fun L : HomComplex.Cochain I A n →+ HomComplex.Cochain J A n => L h)
    (sourceTargetMap_comp (𝟙 I) (scaleMap a) sourceMap (𝟙 A))
  simpa only [fullSourceMap, changeSource, mapped, AddMonoidHom.comp_apply,
    Category.id_comp, Category.comp_id] using hc.symm

private lemma sourceProbe_full {n : ℤ} (a : ℤ) (h : HomComplex.Cochain I A n) :
    sourceProbe n (fullSourceMap a h) = probe n (mapped a h) := by
  rw [fullSourceMap_eq, sourceProbe_change]

private def sourceDefect (a : ℤ) : HomComplex.Cochain J A 2 :=
  coefficientConvolutionDefect (scaleMap a) (changeSource f)
    (changeSource (HomComplex.δ 0 1 g))

private lemma sourceDefect_transport (a : ℤ) :
    sourceDefect a = changeSource (productDefect a) := by
  simpa only [sourceDefect, changeSource, productDefect] using
    (coefficientConvolutionDefect_source sourceMap (scaleMap a) f
      (HomComplex.δ 0 1 g)).symm

private lemma sourceDefect_read (a : ℤ) :
    topRead (sourceProbe 2 (sourceDefect a)) = a * a - a := by
  rw [sourceDefect_transport, sourceProbe_change]
  exact productDefect_read a

private lemma sourceTauDefect_two_zero : coefficientConvolutionDefect (scaleMap 2)
    (changeSource tau) (changeSource tau) = 0 := by
  change coefficientConvolutionDefect (scaleMap 2)
    (sourceTargetMap sourceMap (𝟙 A) tau) (sourceTargetMap sourceMap (𝟙 A) tau) = 0
  rw [← coefficientConvolutionDefect_source sourceMap (scaleMap 2),
    tauDefect_two_zero, map_zero]

example : sourceMap.f 0 sourceUnit = unitCoordinate.inv.hom (1 : ℤ) := sourceUnit_image

example : topRead (sourceProbe 2 (sourceDefect 2)) = 2 := by
  norm_num only [sourceDefect_read]
example : topRead (sourceProbe 2 (sourceDefect 3)) = 6 := by
  norm_num only [sourceDefect_read]
example : topRead (sourceProbe 2 (sourceDefect 6)) = 30 := by
  norm_num only [sourceDefect_read]

example : sourceDefect 2 ≠ 0 := by
  have hi := coefficientConvolutionDefect_source_eq_zero_iff sourceMap (scaleMap 2) f
    (HomComplex.δ 0 1 g)
  change sourceDefect 2 = 0 ↔ productDefect 2 = 0 at hi
  intro h
  have hz := hi.mp h
  have hv := productDefect_read 2
  rw [hz, map_zero, map_zero] at hv
  norm_num at hv

example : changeSource (mapped 2 f) =
    sourceTargetMap (𝟙 J) (scaleMap 2) (changeSource f) := by
  simpa only [changeSource, mapped] using sourceTargetMap_mixed sourceMap (scaleMap 2) f

example : coefficientConvolutionDefect (scaleMap 2)
    (sourceTargetMap sourceIso.inv (𝟙 A) (changeSource f))
    (sourceTargetMap sourceIso.inv (𝟙 A) (changeSource (HomComplex.δ 0 1 g))) =
      productDefect 2 := by
  have h := coefficientConvolutionDefect_source_comp sourceMap sourceIso.inv (scaleMap 2) f
    (HomComplex.δ 0 1 g)
  simpa only [changeSource, Iso.inv_hom_id, sourceTargetMap_id, AddMonoidHom.id_apply,
    productDefect] using h

example : coefficientConvolutionDefect (scaleMap 2) (changeSource tau) (changeSource tau) = 0 :=
  sourceTauDefect_two_zero

example : topRead (sourceProbe 2 (HomComplex.δ 1 2 (fullSourceMap 2 tau) +
    conv (fullSourceMap 2 tau) (fullSourceMap 2 tau))) = -2 := by
  have h := coefficientCurvature_defect_source sourceMap (scaleMap 2) tau
  change HomComplex.δ 1 2 (fullSourceMap 2 tau) +
    conv (fullSourceMap 2 tau) (fullSourceMap 2 tau) =
      fullSourceMap 2 (HomComplex.δ 1 2 tau + conv tau tau) +
        coefficientConvolutionDefect (scaleMap 2) (changeSource tau) (changeSource tau) at h
  rw [sourceTauDefect_two_zero, add_zero] at h
  norm_num only [h, sourceProbe_full, mapped_scalar, map_zsmul, curvature_read]


/-!
## Actual native homotopies of coefficient maps

The complex `W` has `ℤ` in degrees `0` and `1` and identity differential.
Its identity and zero maps have an explicit chain homotopy. The degree-zero
input has nonzero differential and retains its residual term; the nonzero
closed odd input is the boundary of the coefficient-homotopy witness.
The polynomial exterior input `f` also gives the degree-two curvature
boundary for the reflexive coefficient homotopy.
-/

private abbrev Z := ModuleCat.of ℤ ℤ
private def contractLevel (i : ℤ) : M := if i = 0 ∨ i = 1 then Z else 0
private def contractDifferential (i : ℤ) : contractLevel i ⟶ contractLevel (i + 1) := by
  by_cases hi : i = 0
  · subst i; exact 𝟙 Z
  · exact 0
private abbrev W : H := CochainComplex.of contractLevel contractDifferential (by
  intro i
  by_cases hi : i = 0
  · subst i; simp [contractDifferential]
  · simp [contractDifferential, hi])
private lemma contract_d_zero : W.d 0 1 = 𝟙 Z := by
  simpa [contractDifferential] using
    CochainComplex.of_d contractLevel contractDifferential (0 : ℤ)
private lemma contract_d_other (i : ℤ) (hi : i ≠ 0) : W.d i (i + 1) = 0 := by
  simpa [contractDifferential, hi] using CochainComplex.of_d contractLevel contractDifferential i
private lemma contract_level_zero (i : ℤ) (h0 : i ≠ 0) (h1 : i ≠ 1) : IsZero (W.X i) := by
  simpa [contractLevel, h0, h1] using isZero_zero M

private abbrev contracting : HomComplex.Cochain W W (-1) :=
  HomComplex.Cochain.single (p := 1) (q := 0) (𝟙 Z) (-1)
private lemma contracting_delta : HomComplex.δ (-1) 0 contracting =
    HomComplex.Cochain.ofHom (𝟙 W) := by
  apply HomComplex.Cochain.ext
  intro i j hij
  have hj : j = i := by omega
  subst j
  by_cases h0 : i = 0
  · subst i
    rw [HomComplex.δ_v (-1) 0 (by decide) contracting 0 0 rfl (-1) 1 rfl rfl,
      contract_d_zero, contract_d_other (-1) (by decide)]
    simp [contracting, HomComplex.Cochain.single]
  · by_cases h1 : i = 1
    · subst i
      rw [HomComplex.δ_v (-1) 0 (by decide) contracting 1 1 rfl 0 2 rfl rfl,
        contract_d_zero, contract_d_other 1 (by decide)]
      simp [contracting, HomComplex.Cochain.single]
    · exact (contract_level_zero i h0 h1).eq_of_src _ _

private def contraction : Homotopy (𝟙 W) (0 : W ⟶ W) :=
  (HomComplex.Cochain.equivHomotopy (𝟙 W) (0 : W ⟶ W)).symm
    ⟨contracting, by simp only [contracting_delta, HomComplex.Cochain.ofHom_zero, add_zero]⟩

private abbrev inputZero : HomComplex.Cochain I W 0 :=
  HomComplex.Cochain.single (p := 0) (q := 0) unitCoordinate.hom 0
private abbrev inputOdd : HomComplex.Cochain I W 1 :=
  HomComplex.Cochain.single (p := 0) (q := 1) unitCoordinate.hom 1
private def readZero (z : HomComplex.Cochain I W 0) : ℤ :=
  (z.v 0 0 rfl).hom (unitCoordinate.inv.hom (1 : ℤ))
private def readOdd (z : HomComplex.Cochain I W 1) : ℤ :=
  (z.v 0 1 rfl).hom (unitCoordinate.inv.hom (1 : ℤ))
private lemma inputZero_read : readZero inputZero = 1 := by
  simp [readZero, inputZero, HomComplex.Cochain.single, unitCoordinate]
private lemma inputOdd_read : readOdd inputOdd = 1 := by
  simp [readOdd, inputOdd, HomComplex.Cochain.single, unitCoordinate]

private lemma inputZero_delta : HomComplex.δ 0 1 inputZero = inputOdd := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hj : j = 1 := by omega
    subst j
    rw [HomComplex.δ_v 0 1 rfl inputZero 0 1 rfl 0 1 rfl rfl, contract_d_zero]
    simp [inputZero, inputOdd, HomComplex.Cochain.single, HomologicalComplex.single_obj_d]
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ M) i hi).eq_of_src _ _

private lemma inputOdd_closed : HomComplex.δ 1 2 inputOdd = 0 := by
  rw [← inputZero_delta]
  exact HomComplex.δ_δ 0 1 2 inputZero

private lemma negative_input_zero (z : HomComplex.Cochain I W (-1)) : z = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  by_cases hi : i = 0
  · subst i
    have hj : j = -1 := by omega
    subst j
    exact (contract_level_zero (-1) (by decide) (by decide)).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ M) i hi).eq_of_src _ _

private lemma coefficient_zero {n : ℤ} (z : HomComplex.Cochain I W n) :
    sourceTargetMap (𝟙 I) (0 : W ⟶ W) z = 0 := by
  simp only [sourceTargetMap_apply, HomComplex.Cochain.ofHom_zero, HomComplex.Cochain.comp_zero]

private lemma nonclosed_residual :
    (HomComplex.δ 0 1 inputZero).comp (HomComplex.Cochain.ofHomotopy contraction) (by decide) =
      inputZero := by
  have h := coefficientHomotopy_difference contraction inputZero
  have hw : coefficientHomotopyCochain contraction inputZero = 0 := negative_input_zero _
  simp only [sourceTargetMap_id, AddMonoidHom.id_apply, coefficient_zero, sub_zero, hw,
    HomComplex.δ_zero, zero_add] at h
  exact h.symm

private lemma closed_odd_boundary :
    HomComplex.δ 0 1 (coefficientHomotopyCochain contraction inputOdd) = inputOdd := by
  have h := coefficientHomotopy_closed contraction inputOdd inputOdd_closed
  simpa only [sourceTargetMap_id, AddMonoidHom.id_apply, coefficient_zero, sub_zero] using h.symm

example : HomComplex.δ (-1) 0 (HomComplex.Cochain.ofHomotopy contraction) =
    HomComplex.Cochain.ofHom (𝟙 W) - HomComplex.Cochain.ofHom (0 : W ⟶ W) :=
  HomComplex.δ_ofHomotopy contraction
example : readZero inputZero = 1 := inputZero_read
example : readOdd (HomComplex.δ 0 1 inputZero) = 1 := by rw [inputZero_delta, inputOdd_read]
example : HomComplex.δ 0 1 inputZero ≠ 0 := by
  intro h
  have hv := inputOdd_read
  rw [← inputZero_delta, h] at hv
  simp [readOdd] at hv
example : HomComplex.δ 1 2 inputOdd = 0 := inputOdd_closed
example : readOdd (HomComplex.δ 0 1 (coefficientHomotopyCochain contraction inputOdd)) = 1 := by
  rw [closed_odd_boundary, inputOdd_read]
example : readZero ((HomComplex.δ 0 1 inputZero).comp
    (HomComplex.Cochain.ofHomotopy contraction) (by decide)) = 1 := by
  rw [nonclosed_residual, inputZero_read]
example : readZero (HomComplex.δ (-1) 0
    (coefficientHomotopyCochain contraction inputZero)) = 0 := by
  rw [negative_input_zero, HomComplex.δ_zero]
  simp [readZero]

example : sourceTargetMap (𝟙 I) (𝟙 W) inputZero - sourceTargetMap (𝟙 I) (0 : W ⟶ W) inputZero ≠
    HomComplex.δ (-1) 0 (coefficientHomotopyCochain contraction inputZero) := by
  simp only [sourceTargetMap_id, AddMonoidHom.id_apply, coefficient_zero, sub_zero,
    negative_input_zero, HomComplex.δ_zero]
  intro h
  have hv := inputZero_read
  rw [h] at hv
  simp [readZero] at hv

example : (HomComplex.δ 1 2 (sourceTargetMap (𝟙 I) (𝟙 A) f) +
    conv (sourceTargetMap (𝟙 I) (𝟙 A) f) (sourceTargetMap (𝟙 I) (𝟙 A) f)) -
    (HomComplex.δ 1 2 (sourceTargetMap (𝟙 I) (𝟙 A) f) +
      conv (sourceTargetMap (𝟙 I) (𝟙 A) f) (sourceTargetMap (𝟙 I) (𝟙 A) f)) =
      HomComplex.δ 1 2 (conv (coefficientHomotopyCochain (Homotopy.refl (𝟙 A)) f)
        (sourceTargetMap (𝟙 I) (𝟙 A) f) -
        conv (sourceTargetMap (𝟙 I) (𝟙 A) f)
          (coefficientHomotopyCochain (Homotopy.refl (𝟙 A)) f) +
        conv (coefficientHomotopyCochain (Homotopy.refl (𝟙 A)) f)
          (HomComplex.δ 0 1 (coefficientHomotopyCochain (Homotopy.refl (𝟙 A)) f))) :=
  oddCurvature_coefficient_homotopy (Homotopy.refl (𝟙 A)) f delta_f

end MathlibExtTest.TwistingConvolutionPolynomialExteriorSign

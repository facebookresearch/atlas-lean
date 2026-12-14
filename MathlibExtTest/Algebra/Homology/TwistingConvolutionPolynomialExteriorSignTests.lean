/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Algebra.Homology.TwistingConvolutionTransport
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

end MathlibExtTest.TwistingConvolutionPolynomialExteriorSign

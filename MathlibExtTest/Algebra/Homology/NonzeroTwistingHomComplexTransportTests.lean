/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

import MathlibExt.Algebra.Homology.TwistingHomComplexMap
import MathlibExt.CategoryTheory.DGSource.DGCochainCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Monoidal.Internal.Limits
import Mathlib.Tactic

/-!
# A nonzero matrix twist and its actual coefficient square

The coefficient algebra is the existing enriched endomorphism DGA of the
constant complex on `ℤ²`. Its native degree-zero multiplication sends `(a,b)`
to `a` followed by `b`. Thus the primitive twist `E₁₂` and input `E₂₂` have
products `0` and `E₁₂`, and twisted differential `-E₁₂`.

Conjugation by the basis swap is an actual algebra map. It sends the twist and
input to `E₂₁` and `E₁₁`; both routes through the actual twisted complex map
read `-1` in the `E₂₁` coordinate. Zero twist and the unswapped twist read `0`
there. Every model datum and Maurer–Cartan equation is constructed below.
-/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex
open CochainComplex
open scoped TensorProduct

namespace MathlibExtTest.NonzeroTwistingHomComplexTransport

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
private abbrev I : H := 𝟙_ H
private abbrev Z : M := ModuleCat.of ℤ ℤ

local instance allGradedTensors : ∀ X Y : GradedObject ℤ M, GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance
local instance leftEmptyTensor : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance rightEmptyTensor : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance tripleLeft : ∀ X Y Z : GradedObject ℤ M,
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance tripleRight : ∀ X Y Z : GradedObject ℤ M,
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance fourTensorExt : ∀ W X Y Z : GradedObject ℤ M,
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance

private lemma tensor_add_left {K L P Q : H} (f g : K ⟶ L) (h : P ⟶ Q) :
    tensorHom (f + g) h = tensorHom f h + tensorHom g h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_left (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)
private lemma tensor_add_right {K L P Q : H} (f : K ⟶ L) (g h : P ⟶ Q) :
    tensorHom f (g + h) = tensorHom f g + tensorHom f h := by
  apply HomComplex.Cochain.ofHom_injective
  simp only [← HomComplex.Cochain.tensor_ofHom, HomComplex.Cochain.ofHom_add]
  exact HomComplex.Cochain.tensor_add_right (HomComplex.Cochain.ofHom f)
    (HomComplex.Cochain.ofHom g) (HomComplex.Cochain.ofHom h)
private instance hMonoidalPreadditive : MonoidalPreadditive H where
  whiskerLeft_zero := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        HomologicalComplex.tensorHom_zero (𝟙 X : X ⟶ X)
  zero_whiskerRight := by
    intro X Y Z
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        HomologicalComplex.zero_tensorHom (𝟙 X : X ⟶ X)
  whiskerLeft_add := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerLeft_eq_mapBifunctorMap] using
        tensor_add_right (𝟙 X) f g
  add_whiskerRight := by
    intro X Y Z f g
    simpa only [HomologicalComplex.tensorHom,
      HomologicalComplex.whiskerRight_eq_mapBifunctorMap] using
        tensor_add_left f g (𝟙 X)

private abbrev V : H := (HomologicalComplex.single M (ComplexShape.up ℤ) 0).obj
  (ModuleCat.of ℤ (ℤ × ℤ))
private abbrev A : H := MathlibExt.DGSource.dgHomComplex ℤ V V
private instance endMonoid : MonObj A where
  one := eId H V
  mul := eComp H V V V
  one_mul := by
    apply (cancel_epi (λ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_id_comp H V V
  mul_one := by
    apply (cancel_epi (ρ_ A).inv).1
    simpa only [Category.assoc, Iso.inv_hom_id] using e_comp_id H V V
  mul_assoc := (e_assoc' H V V V V).symm
private instance unitComonoid : ComonObj I := ComonObj.instTensorUnit H

private def matrixMap (f : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) : V ⟶ V :=
  (HomologicalComplex.single M (ComplexShape.up ℤ) 0).map (ModuleCat.ofHom f)
private def e12 : V ⟶ V := matrixMap ((LinearMap.snd ℤ ℤ ℤ).prod 0)
private def e21 : V ⟶ V := matrixMap ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ))
private def e11 : V ⟶ V := matrixMap ((LinearMap.fst ℤ ℤ ℤ).prod 0)
private def e22 : V ⟶ V := matrixMap ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.snd ℤ ℤ ℤ))
private def basisSwap : V ⟶ V :=
  matrixMap ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ))

private lemma matrixMap_comp (f g : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)) :
    matrixMap f ≫ matrixMap g = matrixMap (g.comp f) := by
  simpa only [matrixMap] using
    (Functor.map_comp (HomologicalComplex.single M (ComplexShape.up ℤ) 0)
      (ModuleCat.ofHom f) (ModuleCat.ofHom g)).symm
private lemma basisSwap_square : basisSwap ≫ basisSwap = 𝟙 V := by
  have h : ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ)).comp
      ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ)) = LinearMap.id := by
    ext x <;> rfl
  calc
    _ = matrixMap LinearMap.id := by
      simpa only [basisSwap, matrixMap_comp] using congrArg matrixMap h
    _ = _ := by simpa only [matrixMap] using
      Functor.map_id (HomologicalComplex.single M (ComplexShape.up ℤ) 0)
        (ModuleCat.of ℤ (ℤ × ℤ))
private lemma e12_e22 : e12 ≫ e22 = 0 := by
  have h : ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.snd ℤ ℤ ℤ)).comp
      ((LinearMap.snd ℤ ℤ ℤ).prod 0) = 0 := by ext x <;> rfl
  calc
    _ = matrixMap 0 := by
      simpa only [e12, e22, matrixMap_comp] using congrArg matrixMap h
    _ = _ := by simp only [matrixMap, Functor.map_zero]
private lemma e22_e12 : e22 ≫ e12 = e12 := by
  have h : ((LinearMap.snd ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ)).comp
      ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.snd ℤ ℤ ℤ)) =
        (LinearMap.snd ℤ ℤ ℤ).prod 0 := by ext x <;> rfl
  simpa only [e22, e12, matrixMap_comp] using congrArg matrixMap h
private lemma e21_e11 : e21 ≫ e11 = 0 := by
  have h : ((LinearMap.fst ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ)).comp
      ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ)) = 0 := by ext x <;> rfl
  calc
    _ = matrixMap 0 := by
      simpa only [e21, e11, matrixMap_comp] using congrArg matrixMap h
    _ = _ := by simp only [matrixMap, Functor.map_zero]
private lemma e11_e21 : e11 ≫ e21 = e21 := by
  have h : ((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ)).comp
      ((LinearMap.fst ℤ ℤ ℤ).prod 0) =
        (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ) := by ext x <;> rfl
  simpa only [e11, e21, matrixMap_comp] using congrArg matrixMap h
private lemma e12_e11 : e12 ≫ e11 = e12 := by
  have h : ((LinearMap.fst ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ)).comp
      ((LinearMap.snd ℤ ℤ ℤ).prod 0) =
        (LinearMap.snd ℤ ℤ ℤ).prod 0 := by ext x <;> rfl
  simpa only [e12, e11, matrixMap_comp] using congrArg matrixMap h
private lemma e11_e12 : e11 ≫ e12 = 0 := by
  have h : ((LinearMap.snd ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ)).comp
      ((LinearMap.fst ℤ ℤ ℤ).prod 0) = 0 := by ext x <;> rfl
  calc
    _ = matrixMap 0 := by
      simpa only [e11, e12, matrixMap_comp] using congrArg matrixMap h
    _ = _ := by simp only [matrixMap, Functor.map_zero]
private lemma swap_e12 : basisSwap ≫ e12 ≫ basisSwap = e21 := by
  have h : ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ)).comp
      (((LinearMap.snd ℤ ℤ ℤ).prod (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ)).comp
        ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ))) =
          (0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.fst ℤ ℤ ℤ) := by ext x <;> rfl
  simpa only [basisSwap, e12, e21, ← Category.assoc, matrixMap_comp]
    using congrArg matrixMap h
private lemma swap_e22 : basisSwap ≫ e22 ≫ basisSwap = e11 := by
  have h : ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ)).comp
      (((0 : (ℤ × ℤ) →ₗ[ℤ] ℤ).prod (LinearMap.snd ℤ ℤ ℤ)).comp
        ((LinearMap.snd ℤ ℤ ℤ).prod (LinearMap.fst ℤ ℤ ℤ))) =
          (LinearMap.fst ℤ ℤ ℤ).prod 0 := by ext x <;> rfl
  simpa only [basisSwap, e22, e11, ← Category.assoc, matrixMap_comp]
    using congrArg matrixMap h

private def swapLinear (n : ℤ) : HomComplex.Cochain V V n →ₗ[ℤ]
    HomComplex.Cochain V V n where
  toFun := twistedHomComplexMapCochain basisSwap basisSwap
  map_add' := by
    intro x y
    exact (twistedHomComplexMapHom basisSwap basisSwap).map_add x y
  map_smul' := by
    intro r z
    simp only [twistedHomComplexMapCochain, HomComplex.Cochain.smul_comp,
      HomComplex.Cochain.comp_smul]
private def swapA : A ⟶ A where
  f n := ModuleCat.ofHom (swapLinear n)
  comm' := by
    intro i j hij
    have h1 : i + 1 = j := by simpa [ComplexShape.up_Rel] using hij
    subst j
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    change MathlibExt.DGSource.dgDifferential ℤ i
        (twistedHomComplexMapCochain basisSwap basisSwap z) =
      twistedHomComplexMapCochain basisSwap basisSwap
        (MathlibExt.DGSource.dgDifferential ℤ i z)
    rw [MathlibExt.DGSource.dgDifferential_linearHomComplex,
      MathlibExt.DGSource.dgDifferential_linearHomComplex]
    unfold twistedHomComplexMapCochain
    rw [← HomComplex.δ_comp_ofHom, ← HomComplex.δ_ofHom_comp]
private lemma swapA_apply (n : ℤ) (z : A.X n) :
    (swapA.f n).hom z = twistedHomComplexMapCochain basisSwap basisSwap z := rfl

private lemma swap_twice_pre {n : ℤ} (z : HomComplex.Cochain V V n) :
    (HomComplex.Cochain.ofHom basisSwap).comp
        ((HomComplex.Cochain.ofHom basisSwap).comp z (zero_add n)) (zero_add n) = z := by
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, basisSwap_square, HomComplex.Cochain.id_comp]
private lemma conjugate_comp {a b n : ℤ} (h : a + b = n)
    (x : HomComplex.Cochain V V a) (y : HomComplex.Cochain V V b) :
    twistedHomComplexMapCochain basisSwap basisSwap (x.comp y h) =
      (twistedHomComplexMapCochain basisSwap basisSwap x).comp
        (twistedHomComplexMapCochain basisSwap basisSwap y) h := by
  simp only [twistedHomComplexMapCochain,
    HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_second_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain, swap_twice_pre]
private lemma conjugate_dgComp {a b n : ℤ} (h : a + b = n) (x : A.X a) (y : A.X b) :
    (swapA.f n).hom (MathlibExt.DGSource.dgComp ℤ x y h) =
      MathlibExt.DGSource.dgComp ℤ ((swapA.f a).hom x) ((swapA.f b).hom y) h := by
  simp only [MathlibExt.DGSource.dgComp_linearHomComplex, swapA_apply,
    twistedHomComplexMapCochain, HomComplex.Cochain.comp_units_smul,
    HomComplex.Cochain.units_smul_comp]
  exact congrArg (fun z => (a * b).negOnePow • z) (conjugate_comp h x y)
private lemma tensor_map_value (f g : A ⟶ A) (a b n : ℤ) (h : a + b = n)
    (x : A.X a) (y : A.X b) :
    ((tensorHom f g).f n).hom ((ιTensorObj A A a b n h).hom (x ⊗ₜ[ℤ] y)) =
      (ιTensorObj A A a b n h).hom ((f.f a).hom x ⊗ₜ[ℤ] (g.f b).hom y) := by
  have e := HomologicalComplex.ι_mapBifunctorMap
    (f₁ := f) (f₂ := g) (F := curriedTensor M) (c := ComplexShape.up ℤ) a b n h
  have e' : ιTensorObj A A a b n h ≫ (tensorHom f g).f n =
      ((f.f a) ⊗ₘ (g.f b)) ≫ ιTensorObj A A a b n h := by
    simpa only [HomologicalComplex.tensorHom, curriedTensor_map_app,
      curriedTensor_obj_map, ← Category.assoc, ← MonoidalCategory.tensorHom_def] using e
  simpa only [ModuleCat.comp_apply, ModuleCat.tensorHom_tmul] using
    ConcreteCategory.congr_hom e' (x ⊗ₜ[ℤ] y)
private lemma mul_value (a b n : ℤ) (h : a + b = n) (x : A.X a) (y : A.X b) :
    ((eComp H V V V).f n).hom
        ((ιTensorObj A A a b n h).hom (x ⊗ₜ[ℤ] y)) =
      MathlibExt.DGSource.dgComp ℤ x y h := rfl

private abbrev unitCoordinate : I.X 0 ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) 0 Z
private def pointMap {n : ℤ} (z : A.X n) : I.X 0 ⟶ A.X n :=
  ModuleCat.ofHom
    { toFun := fun r => r • z
      map_add' := fun r s => add_smul r s z
      map_smul' := fun r s => by simp only [smul_smul] <;> rfl }
private def point {n : ℤ} (z : A.X n) : HomComplex.Cochain I A n :=
  HomComplex.Cochain.single (p := 0) (q := n) (pointMap z) n
private def probe (n : ℤ) : HomComplex.Cochain I A n →ₗ[ℤ] A.X n :=
  ({ toFun := fun z => (z.v 0 n (zero_add n)).hom (unitCoordinate.inv.hom (1 : ℤ))
     map_zero' := by simp
     map_add' := by intro z w; simp [HomComplex.Cochain.add_v] } :
    HomComplex.Cochain I A n →+ A.X n).toIntLinearMap
private lemma probe_point {n : ℤ} (z : A.X n) : probe n (point z) = z := by
  simp [probe, point, HomComplex.Cochain.single, pointMap, unitCoordinate]
private lemma probe_injective (n : ℤ) : Function.Injective (probe n) := by
  intro z w h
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

private lemma V_zero (i : ℤ) (hi : i ≠ 0) : IsZero (V.X i) :=
  HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
    (ModuleCat.of ℤ (ℤ × ℤ)) i hi
private lemma inner_nonzero_degree {n : ℤ} (hn : n ≠ 0)
    (z : HomComplex.Cochain V V n) : z = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  change z.v i j hij = 0
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by omega
    exact (V_zero j hj).eq_of_tgt _ _
  · exact (V_zero i hi).eq_of_src _ _
private lemma A_zero (n : ℤ) (hn : n ≠ 0) : IsZero (A.X n) := by
  change IsZero (ModuleCat.of ℤ (HomComplex.Cochain V V n))
  rw [IsZero.iff_id_eq_zero]
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro z
  change z = 0
  exact inner_nonzero_degree hn z
private lemma unit_degree_one_zero (z : HomComplex.Cochain I A 1) : z = 0 := by
  apply HomComplex.Cochain.ext
  intro i j hij
  change z.v i j hij = 0
  by_cases hi : i = 0
  · have hj : j ≠ 0 := by omega
    exact (A_zero j hj).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (ComplexShape.up ℤ) 0
      (𝟙_ M) i hi).eq_of_src _ _

private def value (h : V ⟶ V) : I ⟶ A :=
  (HomComplex.Cocycle.mk (point (HomComplex.Cochain.ofHom h)) 1 (zero_add 1)
    (unit_degree_one_zero _)).homOf
private lemma value_ofHom (h : V ⟶ V) :
    HomComplex.Cochain.ofHom (value h) = point (HomComplex.Cochain.ofHom h) := by
  exact HomComplex.Cocycle.cochain_ofHom_homOf_eq_coe _
private lemma probe_value (h : V ⟶ V) :
    probe 0 (HomComplex.Cochain.ofHom (value h)) = HomComplex.Cochain.ofHom h := by
  rw [value_ofHom, probe_point]
private lemma value_id : value (𝟙 V) = eId H V := by
  apply HomComplex.Cochain.ofHom_injective
  apply probe_injective 0
  rw [probe_value]
  change HomComplex.Cochain.ofHom (𝟙 V) = MathlibExt.DGSource.dgId ℤ V
  exact (MathlibExt.DGSource.dgId_linearHomComplex ℤ V).symm
private lemma value_comp (h k : V ⟶ V) :
    (λ_ I).inv ≫ (value h ⊗ₘ value k) ≫ eComp H V V V = value (h ≫ k) := by
  apply HomComplex.Cochain.ofHom_injective
  apply probe_injective 0
  have hc : conv (HomComplex.Cochain.ofHom (value h))
      (HomComplex.Cochain.ofHom (value k)) =
    HomComplex.Cochain.ofHom ((λ_ I).inv ≫ (value h ⊗ₘ value k) ≫ eComp H V V V) := by
    simp only [conv, HomComplex.Cochain.tensor_ofHom, ← HomComplex.Cochain.ofHom_comp,
      show ComonObj.comul (X := I) = (λ_ I).inv from rfl]
  rw [← hc, probe_conv, probe_value, probe_value, probe_value]
  simp only [MathlibExt.DGSource.dgComp_linearHomComplex, zero_mul, Int.negOnePow_zero,
    one_smul, ← HomComplex.Cochain.ofHom_comp]
private lemma value_comp_hom (h k : V ⟶ V) :
    (value h ⊗ₘ value k) ≫ eComp H V V V = (λ_ I).hom ≫ value (h ≫ k) := by
  apply (cancel_epi (λ_ I).inv).1
  simpa only [Category.assoc, Iso.inv_hom_id_assoc] using value_comp h k
private lemma value_swap (h : V ⟶ V) : value h ≫ swapA =
    value (basisSwap ≫ h ≫ basisSwap) := by
  apply HomComplex.Cochain.ofHom_injective
  apply probe_injective 0
  change (swapA.f 0).hom (probe 0 (HomComplex.Cochain.ofHom (value h))) = _
  rw [probe_value, probe_value, swapA_apply]
  simp only [twistedHomComplexMapCochain, ← HomComplex.Cochain.ofHom_comp, Category.assoc]
private instance swapMonHom : IsMonHom swapA where
  one_hom := by
    change eId H V ≫ swapA = eId H V
    calc
      _ = value (𝟙 V) ≫ swapA := by rw [value_id]
      _ = value (basisSwap ≫ 𝟙 V ≫ basisSwap) := value_swap (𝟙 V)
      _ = value (𝟙 V) := by rw [Category.id_comp, basisSwap_square]
      _ = _ := value_id
  mul_hom := by
    change eComp H V V V ≫ swapA = (swapA ⊗ₘ swapA) ≫ eComp H V V V
    apply HomologicalComplex.Hom.ext
    funext n
    apply HomologicalComplex.mapBifunctor.hom_ext (c := ComplexShape.up ℤ)
    intro a b hab
    apply ModuleCat.hom_ext
    apply TensorProduct.ext
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    simp only [HomologicalComplex.comp_f, ModuleCat.comp_apply,
      tensor_map_value, mul_value]
    exact conjugate_dgComp hab x y

private abbrev U : H := (HomologicalComplex.single M (ComplexShape.up ℤ) (-1)).obj Z
private abbrev C : H := I ⊞ U
private def counit : C ⟶ I := biprod.desc (𝟙 I) 0
private def comul : C ⟶ C ⊗ C :=
  biprod.desc
    ((λ_ I).inv ≫ ((biprod.inl : I ⟶ C) ⊗ₘ (biprod.inl : I ⟶ C)))
    ((λ_ U).inv ≫ ((biprod.inl : I ⟶ C) ⊗ₘ (biprod.inr : U ⟶ C)) +
      (ρ_ U).inv ≫ ((biprod.inr : U ⟶ C) ⊗ₘ (biprod.inl : I ⟶ C)))
private instance primitiveComonoid : ComonObj C where
  counit := counit
  comul := comul
  counit_comul := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit, biprod.inl_desc,
        MonoidalCategory.id_tensorHom]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.zero_tensor,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.id_tensorHom]
      monoidal
  comul_counit := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit, biprod.inl_desc,
        MonoidalCategory.tensorHom_id]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc, counit,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_zero,
        zero_comp, comp_zero, add_zero, zero_add, MonoidalCategory.tensorHom_id]
      monoidal
  comul_assoc := by
    apply biprod.hom_ext'
    · simp only [← Category.assoc, comul, biprod.inl_desc]
      simp only [Category.assoc, MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc, biprod.inl_desc]
      monoidal
    · simp only [← Category.assoc, comul, biprod.inr_desc]
      simp only [Category.assoc, Preadditive.comp_add, Preadditive.add_comp,
        MonoidalCategory.tensorHom_comp_whiskerLeft,
        MonoidalCategory.tensorHom_comp_whiskerLeft_assoc,
        MonoidalCategory.tensorHom_comp_whiskerRight,
        MonoidalCategory.tensorHom_comp_whiskerRight_assoc,
        biprod.inl_desc, biprod.inr_desc, MonoidalPreadditive.tensor_add,
        MonoidalPreadditive.add_tensor, add_assoc]
      congr 1
      · monoidal
      · congr 1 <;> monoidal

private abbrev uCoordinate : U.X (-1) ≅ Z :=
  singleObjXSelf (ComplexShape.up ℤ) (-1) Z
private def scalarShift : HomComplex.Cochain U I 1 :=
  HomComplex.Cochain.single (p := -1) (q := 0)
    (uCoordinate.hom ≫ unitCoordinate.inv) 1
private def zeta (h : V ⟶ V) : HomComplex.Cochain U A 1 :=
  scalarShift.comp (HomComplex.Cochain.ofHom (value h)) (add_zero 1)
private def before {K L : H} {n : ℤ} (f : K ⟶ L) (z : HomComplex.Cochain L A n) :
    HomComplex.Cochain K A n :=
  (HomComplex.Cochain.ofHom f).comp z (zero_add n)
private def tau (h : V ⟶ V) : HomComplex.Cochain C A 1 :=
  before (biprod.snd : C ⟶ U) (zeta h)
private def input (h : V ⟶ V) : HomComplex.Cochain C A 0 :=
  HomComplex.Cochain.ofHom (counit ≫ value h)
private def probeU : HomComplex.Cochain U A 1 →ₗ[ℤ] A.X 0 :=
  ({ toFun := fun z => (z.v (-1) 0 (by decide)).hom (uCoordinate.inv.hom (1 : ℤ))
     map_zero' := by simp
     map_add' := by intro z w; simp [HomComplex.Cochain.add_v] } :
    HomComplex.Cochain U A 1 →+ A.X 0).toIntLinearMap
private lemma probeU_zeta (h : V ⟶ V) : probeU (zeta h) =
    HomComplex.Cochain.ofHom h := by
  change (value h).f 0 ((scalarShift.v (-1) 0 (by decide)).hom
    (uCoordinate.inv.hom (1 : ℤ))) = _
  have he : (scalarShift.v (-1) 0 (by decide)).hom
      (uCoordinate.inv.hom (1 : ℤ)) = unitCoordinate.inv.hom (1 : ℤ) := by
    simp [scalarShift, HomComplex.Cochain.single, ModuleCat.comp_apply]
  rw [he]
  exact probe_value h

private lemma before_inl_tau (h : V ⟶ V) :
    before (biprod.inl : I ⟶ C) (tau h) = 0 := by
  unfold tau before
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp]
  simp only [biprod.inl_snd, HomComplex.Cochain.ofHom_zero, HomComplex.Cochain.zero_comp]
private lemma before_inr_tau (h : V ⟶ V) :
    before (biprod.inr : U ⟶ C) (tau h) = zeta h := by
  unfold tau before
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp]
  simp only [biprod.inr_snd, HomComplex.Cochain.id_comp]
private lemma before_inl_input (h : V ⟶ V) :
    before (biprod.inl : I ⟶ C) (input h) = HomComplex.Cochain.ofHom (value h) := by
  unfold before input
  rw [← HomComplex.Cochain.ofHom_comp]
  simp only [← Category.assoc, counit, biprod.inl_desc, Category.id_comp]
private lemma before_inr_input (h : V ⟶ V) :
    before (biprod.inr : U ⟶ C) (input h) = 0 := by
  unfold before input
  rw [← HomComplex.Cochain.ofHom_comp]
  simp only [← Category.assoc, counit, biprod.inr_desc, zero_comp,
    HomComplex.Cochain.ofHom_zero]
private lemma before_conv {m n : ℤ} (a : HomComplex.Cochain C A m)
    (b : HomComplex.Cochain C A n) :
    before (biprod.inr : U ⟶ C) (conv a b) =
      before (λ_ U).inv ((HomComplex.Cochain.tensor
        (before (biprod.inl : I ⟶ C) a) (before (biprod.inr : U ⟶ C) b)).comp
          (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero (m + n))) +
      before (ρ_ U).inv ((HomComplex.Cochain.tensor
        (before (biprod.inr : U ⟶ C) a) (before (biprod.inl : I ⟶ C) b)).comp
          (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero (m + n))) := by
  have he : (biprod.inr : U ⟶ C) ≫ ComonObj.comul (X := C) =
      (λ_ U).inv ≫ ((biprod.inl : I ⟶ C) ⊗ₘ (biprod.inr : U ⟶ C)) +
      (ρ_ U).inv ≫ ((biprod.inr : U ⟶ C) ⊗ₘ (biprod.inl : I ⟶ C)) := by
    simp only [comul, biprod.inr_desc]
  calc
    _ = ((HomComplex.Cochain.ofHom ((biprod.inr : U ⟶ C) ≫
          ComonObj.comul (X := C))).comp (HomComplex.Cochain.tensor a b)
            (zero_add (m + n))).comp
              (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero (m + n)) := by
        simp only [before, conv, HomComplex.Cochain.ofHom_comp,
          HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain]
    _ = _ := by
      rw [he]
      simp only [HomComplex.Cochain.ofHom_add, HomComplex.Cochain.add_comp,
        HomComplex.Cochain.ofHom_comp,
        HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
        HomComplex.Cochain.ofHom_tensorHom_comp_tensor, before]

private lemma right_zeta_product (h k : V ⟶ V) :
    before (ρ_ U).inv ((HomComplex.Cochain.tensor (zeta h)
      (HomComplex.Cochain.ofHom (value k))).comp
        (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero 1)) = zeta (h ≫ k) := by
  have hv := value_comp_hom h k
  change (HomComplex.Cochain.ofHom (ρ_ U).inv).comp
      ((HomComplex.Cochain.tensor (scalarShift.comp
        (HomComplex.Cochain.ofHom (value h)) (add_zero 1))
        (HomComplex.Cochain.ofHom (value k))).comp
          (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero 1)) (zero_add 1) = _
  rw [show HomComplex.Cochain.ofHom (value k) =
      (HomComplex.Cochain.ofHom (𝟙 I)).comp
        (HomComplex.Cochain.ofHom (value k)) (zero_add 0) by
      rw [HomComplex.Cochain.id_comp],
    ← HomComplex.Cochain.tensor_comp_ofHom_tensorHom,
    HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, hv,
    HomComplex.Cochain.ofHom_comp,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain]
  have hu : (λ_ I).hom = (ρ_ I).hom := unitors_equal
  rw [hu, HomComplex.Cochain.rightUnitor_inv_comp_tensor_ofHom_id_comp_rightUnitor]
private lemma left_zeta_product (h k : V ⟶ V) :
    before (λ_ U).inv ((HomComplex.Cochain.tensor
      (HomComplex.Cochain.ofHom (value h)) (zeta k)).comp
        (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero 1)) = zeta (h ≫ k) := by
  have hv := value_comp_hom h k
  change (HomComplex.Cochain.ofHom (λ_ U).inv).comp
      ((HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (value h))
        (scalarShift.comp (HomComplex.Cochain.ofHom (value k)) (add_zero 1))).comp
          (HomComplex.Cochain.ofHom (eComp H V V V)) (add_zero 1)) (zero_add 1) = _
  rw [show HomComplex.Cochain.ofHom (value h) =
      (HomComplex.Cochain.ofHom (𝟙 I)).comp
        (HomComplex.Cochain.ofHom (value h)) (zero_add 0) by
      rw [HomComplex.Cochain.id_comp],
    ← HomComplex.Cochain.tensor_comp_ofHom_tensorHom,
    HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, hv,
    HomComplex.Cochain.ofHom_comp,
    ← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain,
    HomComplex.Cochain.leftUnitor_inv_comp_tensor_ofHom_id_comp_leftUnitor]
private lemma before_conv_tau_input (h k : V ⟶ V) :
    before (biprod.inr : U ⟶ C) (conv (tau h) (input k)) = zeta (h ≫ k) := by
  rw [before_conv, before_inl_tau, before_inr_tau, before_inl_input, before_inr_input]
  simp only [HomComplex.Cochain.tensor_zero_left, HomComplex.Cochain.zero_comp,
    before, HomComplex.Cochain.comp_zero, zero_add]
  exact right_zeta_product h k
private lemma before_conv_input_tau (h k : V ⟶ V) :
    before (biprod.inr : U ⟶ C) (conv (input h) (tau k)) = zeta (h ≫ k) := by
  rw [before_conv, before_inl_input, before_inr_input, before_inl_tau, before_inr_tau]
  simp only [HomComplex.Cochain.tensor_zero_left, HomComplex.Cochain.zero_comp,
    before, HomComplex.Cochain.comp_zero, add_zero]
  exact left_zeta_product h k
private lemma before_twisted (h k : V ⟶ V) :
    before (biprod.inr : U ⟶ C) (twistedDifferential (tau h) (input k)) =
      zeta (h ≫ k) - zeta (k ≫ h) := by
  simp only [twistedDifferential, input, HomComplex.δ_ofHom, Int.negOnePow_zero,
    one_smul, zero_add]
  change before (biprod.inr : U ⟶ C)
      (conv (tau h) (input k) - conv (input k) (tau h)) = _
  simp only [before, HomComplex.Cochain.comp_sub]
  change before (biprod.inr : U ⟶ C) (conv (tau h) (input k)) -
    before (biprod.inr : U ⟶ C) (conv (input k) (tau h)) = _
  rw [before_conv_tau_input, before_conv_input_tau]

private lemma C_zero (p : ℤ) (hp : p ≠ 0) (hu : p ≠ -1) : IsZero (C.X p) := by
  rw [IsZero.iff_id_eq_zero]
  have hi : IsZero (I.X p) := HomologicalComplex.isZero_single_obj_X
    (ComplexShape.up ℤ) 0 (𝟙_ M) p hp
  have hz : IsZero (U.X p) := HomologicalComplex.isZero_single_obj_X
    (ComplexShape.up ℤ) (-1) Z p hu
  have ht : 𝟙 (C.X p) = (biprod.fst : C ⟶ I).f p ≫ (biprod.inl : I ⟶ C).f p +
      (biprod.snd : C ⟶ U).f p ≫ (biprod.inr : U ⟶ C).f p := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.add_f_apply,
      HomologicalComplex.id_f] using HomologicalComplex.congr_hom
        (biprod.total : (biprod.fst : C ⟶ I) ≫ (biprod.inl : I ⟶ C) +
          (biprod.snd : C ⟶ U) ≫ (biprod.inr : U ⟶ C) = 𝟙 C).symm p
  have hf : (biprod.fst : C ⟶ I).f p = 0 := hi.eq_of_tgt _ _
  have hg : (biprod.snd : C ⟶ U).f p = 0 := hz.eq_of_tgt _ _
  simpa only [hf, hg, zero_comp, zero_add] using ht
private lemma degree_two_zero (z : HomComplex.Cochain C A 2) : z = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  change z.v p q hpq = 0
  by_cases hq : q = 0
  · have hp : p ≠ 0 := by omega
    have hu : p ≠ -1 := by omega
    exact (C_zero p hp hu).eq_of_src _ _
  · exact (A_zero q hq).eq_of_tgt _ _
private def model (h : V ⟶ V) : MaurerCartan (R := ℤ) (C := C) (A := A) where
  tau := tau h
  isMC := degree_two_zero _

private lemma map_tau (h : V ⟶ V) :
    twistedHomComplexMapCochain (𝟙 C) swapA (tau h) =
      tau (basisSwap ≫ h ≫ basisSwap) := by
  simp only [twistedHomComplexMapCochain, HomComplex.Cochain.id_comp]
  unfold tau before zeta
  rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, value_swap]
private lemma map_input (h : V ⟶ V) :
    twistedHomComplexMapCochain (𝟙 C) swapA (input h) =
      input (basisSwap ≫ h ≫ basisSwap) := by
  simp only [twistedHomComplexMapCochain, HomComplex.Cochain.id_comp]
  unfold input
  rw [← HomComplex.Cochain.ofHom_comp, Category.assoc, value_swap]
private lemma mapped_tau : ((model e12).map (𝟙 C) swapA).tau = tau e21 := by
  change twistedHomComplexMapCochain (𝟙 C) swapA (tau e12) = _
  rw [map_tau, swap_e12]
private lemma mapped_input : twistedHomComplexMapCochain (𝟙 C) swapA (input e22) =
    input e11 := by rw [map_input, swap_e22]

private abbrev vCoordinate : V.X 0 ≅ ModuleCat.of ℤ (ℤ × ℤ) :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℤ (ℤ × ℤ))
private def read12 : A.X 0 →ₗ[ℤ] ℤ :=
  (LinearMap.fst ℤ ℤ ℤ).comp (vCoordinate.hom.hom.comp
    (MathlibExt.DGSource.cochainEval ℤ (vCoordinate.inv.hom (0, 1)) 0 0 rfl))
private def read21 : A.X 0 →ₗ[ℤ] ℤ :=
  (LinearMap.snd ℤ ℤ ℤ).comp (vCoordinate.hom.hom.comp
    (MathlibExt.DGSource.cochainEval ℤ (vCoordinate.inv.hom (1, 0)) 0 0 rfl))
private lemma read12_e12 : read12 (HomComplex.Cochain.ofHom e12) = 1 := by
  simp [read12, MathlibExt.DGSource.cochainEval_apply, HomComplex.Cochain.ofHom_v,
    e12, matrixMap, HomologicalComplex.single_map_f_self, vCoordinate, V]
private lemma read21_e12 : read21 (HomComplex.Cochain.ofHom e12) = 0 := by
  simp [read21, MathlibExt.DGSource.cochainEval_apply, HomComplex.Cochain.ofHom_v,
    e12, matrixMap, HomologicalComplex.single_map_f_self, vCoordinate, V]
private lemma read21_e21 : read21 (HomComplex.Cochain.ofHom e21) = 1 := by
  simp [read21, MathlibExt.DGSource.cochainEval_apply, HomComplex.Cochain.ofHom_v,
    e21, matrixMap, HomologicalComplex.single_map_f_self, vCoordinate, V]
private lemma value_zero : value (0 : V ⟶ V) = 0 := by
  apply HomComplex.Cochain.ofHom_injective
  apply probe_injective 0
  simp only [probe_value, HomComplex.Cochain.ofHom_zero, map_zero]
private lemma zeta_zero : zeta (0 : V ⟶ V) = 0 := by
  simp only [zeta, value_zero, HomComplex.Cochain.ofHom_zero,
    HomComplex.Cochain.comp_zero]
private def observed12 (z : HomComplex.Cochain C A 1) : ℤ :=
  read12 (probeU (before (biprod.inr : U ⟶ C) z))
private def observed21 (z : HomComplex.Cochain C A 1) : ℤ :=
  read21 (probeU (before (biprod.inr : U ⟶ C) z))
private lemma original_read :
    observed12 (twistedDifferential (model e12).tau (input e22)) = -1 := by
  unfold observed12
  rw [show (model e12).tau = tau e12 from rfl, before_twisted, e12_e22, e22_e12,
    zeta_zero, zero_sub, map_neg, probeU_zeta, map_neg, read12_e12]
private lemma mapped_read : observed21 (twistedDifferential
    ((model e12).map (𝟙 C) swapA).tau
      (twistedHomComplexMapCochain (𝟙 C) swapA (input e22))) = -1 := by
  rw [mapped_tau, mapped_input]
  unfold observed21
  rw [before_twisted, e21_e11, e11_e21, zeta_zero, zero_sub,
    map_neg, probeU_zeta, map_neg, read21_e21]

example : (model e12).tau ≠ 0 := by
  intro h
  have he : observed12 (model e12).tau = 1 := by
    unfold observed12
    rw [show (model e12).tau = tau e12 from rfl, before_inr_tau, probeU_zeta, read12_e12]
  rw [h] at he
  simp [observed12, before] at he

example : observed21 ((model e12).map (𝟙 C) swapA).tau = 1 := by
  rw [mapped_tau]
  unfold observed21
  rw [before_inr_tau, probeU_zeta, read21_e21]

example : observed12 (twistedDifferential (model e12).tau (input e22)) = -1 := original_read

example : (twistedHomComplexMapCochain (𝟙 C) swapA
      (twistedDifferential (model e12).tau (input e22)) =
    twistedDifferential ((model e12).map (𝟙 C) swapA).tau
      (twistedHomComplexMapCochain (𝟙 C) swapA (input e22))) ∧
    observed21 (twistedHomComplexMapCochain (𝟙 C) swapA
      (twistedDifferential (model e12).tau (input e22))) = -1 := by
  refine ⟨twistedHomComplexMapCochain_twistedDifferential
    (model e12) (𝟙 C) swapA (input e22), ?_⟩
  rw [twistedHomComplexMapCochain_twistedDifferential]
  exact mapped_read

private lemma zero_twist_read : observed21 (twistedDifferential
    (0 : HomComplex.Cochain C A 1) (input e11)) = 0 := by
  simp [twistedDifferential, input, observed21, before]
private lemma unswapped_read : observed21 (twistedDifferential
    (model e12).tau (input e11)) = 0 := by
  unfold observed21
  rw [show (model e12).tau = tau e12 from rfl, before_twisted, e12_e11, e11_e12,
    zeta_zero, sub_zero, probeU_zeta, read21_e12]

example : observed21 (twistedDifferential (0 : HomComplex.Cochain C A 1)
      (input e11)) = 0 ∧
    twistedDifferential (0 : HomComplex.Cochain C A 1) (input e11) ≠
      twistedDifferential ((model e12).map (𝟙 C) swapA).tau
        (twistedHomComplexMapCochain (𝟙 C) swapA (input e22)) := by
  refine ⟨zero_twist_read, ?_⟩
  intro h
  have hv := congrArg observed21 h
  rw [zero_twist_read, mapped_read] at hv
  norm_num at hv

example : observed21 (twistedDifferential (model e12).tau (input e11)) = 0 ∧
    twistedDifferential (model e12).tau (input e11) ≠
      twistedDifferential ((model e12).map (𝟙 C) swapA).tau
        (twistedHomComplexMapCochain (𝟙 C) swapA (input e22)) := by
  refine ⟨unswapped_read, ?_⟩
  intro h
  have hv := congrArg observed21 h
  rw [unswapped_read, mapped_read] at hv
  norm_num at hv

private abbrev F := twistedHomComplexMap (model e12) (𝟙 C) swapA
private abbrev X := twistedHomComplex (model e12).tau (model e12).isMC
private abbrev Y := twistedHomComplex ((model e12).map (𝟙 C) swapA).tau
  ((model e12).map (𝟙 C) swapA).isMC
private lemma bundled_left_read : observed21
    ((F.f 1).hom ((X.d 0 1).hom (input e22))) = -1 := by
  change observed21 (twistedHomComplexMapCochain (𝟙 C) swapA
    (twistedDifferential (model e12).tau (input e22))) = -1
  rw [twistedHomComplexMapCochain_twistedDifferential]
  exact mapped_read
private lemma bundled_right_read : observed21
    ((Y.d 0 1).hom ((F.f 0).hom (input e22))) = -1 := by
  change observed21 (twistedDifferential ((model e12).map (𝟙 C) swapA).tau
    (twistedHomComplexMapCochain (𝟙 C) swapA (input e22))) = -1
  exact mapped_read

example : F.f 0 ≫ Y.d 0 1 = X.d 0 1 ≫ F.f 1 ∧
    observed21 ((F.f 1).hom ((X.d 0 1).hom (input e22))) = -1 ∧
    observed21 ((Y.d 0 1).hom ((F.f 0).hom (input e22))) = -1 :=
  ⟨F.comm 0 1, bundled_left_read, bundled_right_read⟩

end MathlibExtTest.NonzeroTwistingHomComplexTransport

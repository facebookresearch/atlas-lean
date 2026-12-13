/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Algebra.Homology.TwistingConvolutionDefectHomology
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.Algebra.Homology.SingleHomology
import Mathlib.Tactic

/-!
# Nonzero integer defect classes on the unit complex

The unit source and coefficient algebra are the integer complex concentrated
in degree zero. The native Hom-complex homology is identified with `ℤ` using
its zero-map kernel/cokernel data and evaluation on the original unit. The
coefficient map `2·id` has defect class `2`, not zero or the original unit
class. Native coefficient composition gives the equality `30 = 24 + 6`.
-/

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CochainComplex HomComplex.Cochain

namespace MathlibExtTest.TwistingConvolutionDefectUnitHomology

private abbrev M := ModuleCat.{0} ℤ
private abbrev H := CochainComplex M ℤ
local instance instTensor : ∀ (X Y : GradedObject ℤ M), GradedObject.HasTensor X Y := by
  intro X Y; dsimp only [GradedObject.HasTensor, GradedObject.HasMap]; intro i; infer_instance
local instance instEmptyLeft : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by intros; infer_instance
local instance instEmptyRight : ∀ (X : M), PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by intros; infer_instance
local instance instTensorThreeLeft : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensor₁₂Tensor X Y Z := by intros; infer_instance
local instance instTensorThreeRight : ∀ (X Y Z : GradedObject ℤ M),
    GradedObject.HasGoodTensorTensor₂₃ X Y Z := by intros; infer_instance
local instance instTensorFour : ∀ (W X Y Z : GradedObject ℤ M),
    GradedObject.HasTensor₄ObjExt W X Y Z := by intros; infer_instance
private abbrev I : H := 𝟙_ H
local instance instUnitCoalgebra : ComonObj I := ComonObj.instTensorUnit H
private abbrev K := linearHomComplex ℤ I I
private abbrev S := K.sc' (-1) 0 1
private abbrev u : I.X 0 ≅ ModuleCat.of ℤ ℤ :=
  HomologicalComplex.singleObjXSelf (.up ℤ) 0 (ModuleCat.of ℤ ℤ)
private def coef (a : ℤ) : I ⟶ I := a • 𝟙 I
private abbrev scalar (a : ℤ) : HomComplex.Cocycle I I 0 := HomComplex.Cocycle.ofHom (coef a)
private abbrev e : HomComplex.Cochain I I 0 := HomComplex.Cochain.ofHom (𝟙 I)

private lemma scalar_cochain (a : ℤ) : (scalar a).1 = a • e :=
  HomComplex.Cochain.ofHom_smul a (𝟙 I)
private lemma unit_product : conv e e = e := by
  change ((HomComplex.Cochain.ofHom (λ_ I).inv).comp
      (HomComplex.Cochain.tensor (HomComplex.Cochain.ofHom (𝟙 I))
        (HomComplex.Cochain.ofHom (𝟙 I))) (by decide)).comp
      (HomComplex.Cochain.ofHom (λ_ I).hom) (by decide) = _
  rw [HomComplex.Cochain.tensor_ofHom_id_id, HomComplex.Cochain.comp_id,
    ← HomComplex.Cochain.ofHom_comp, Iso.inv_hom_id]

private lemma cochain_zero (i : ℤ) (hi : i ≠ 0) (z : HomComplex.Cochain I I i) : z = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  by_cases hp : p = 0
  · subst p
    have hq : q ≠ 0 := by omega
    exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ M) q hq).eq_of_tgt _ _
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ M) p hp).eq_of_src _ _
private lemma sc_f : S.f = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  change HomComplex.δ (-1) 0 z = 0
  rw [cochain_zero (-1) (by decide) z, HomComplex.δ_zero]
private lemma sc_g : S.g = 0 := by
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro z
  exact cochain_zero 1 (by decide) (HomComplex.δ 0 1 z)
private abbrev Q := S.moduleCatLeftHomologyData
private abbrev Z := ShortComplex.LeftHomologyData.ofZeros S sc_f sc_g
private abbrev scIso := K.homologyIsoSc' (-1) 0 1
  (CochainComplex.prev ℤ 0) (CochainComplex.next ℤ 0)
private abbrev termIso : K.homology 0 ≅ K.X 0 := scIso ≪≫ Z.homologyIso

private lemma original_projection : Q.π ≫ Q.homologyIso.inv ≫ Z.homologyIso.hom = Q.i := by
  have hz : Z.cyclesIso.hom = S.iCycles := by
    have h := Z.cyclesIso_hom_comp_i
    change Z.cyclesIso.hom ≫ 𝟙 _ = S.iCycles at h
    simpa only [Category.comp_id] using h
  calc
    _ = Q.cyclesIso.inv ≫ S.homologyπ ≫ Z.homologyIso.hom := by
      rw [Q.π_comp_homologyIso_inv_assoc]
    _ = Q.cyclesIso.inv ≫ Z.cyclesIso.hom ≫ Z.π := by
      rw [Z.homologyπ_comp_homologyIso_hom]
    _ = Q.cyclesIso.inv ≫ S.iCycles := by
      change Q.cyclesIso.inv ≫ (Z.cyclesIso.hom ≫ 𝟙 _) = _
      rw [Category.comp_id, hz]
    _ = Q.i := Q.cyclesIso_inv_comp_iCycles
private lemma term_class (f : HomComplex.Cocycle I I 0) :
    termIso.hom (homComplexClass f) = f.1 := by
  change Z.homologyIso.hom (scIso.hom (scIso.inv
    (Q.homologyIso.inv (Q.π ⟨f.1, f.2⟩)))) = _
  have hc (x : S.homology) : scIso.hom (scIso.inv x) = x := by
    simpa only [ModuleCat.comp_apply, ModuleCat.id_apply] using
      ConcreteCategory.congr_hom scIso.inv_hom_id x
  rw [hc]
  simpa only [ModuleCat.comp_apply] using
    ConcreteCategory.congr_hom original_projection ⟨f.1, f.2⟩

private def eval0 : K.X 0 →ₗ[ℤ] ℤ where
  toFun z := u.hom.hom ((z.v 0 0 rfl).hom (u.inv.hom 1))
  map_add' := by intros; simp [HomComplex.Cochain.add_v]
  map_smul' := by intros; simp [HomComplex.Cochain.smul_v]
private lemma eval_e : eval0 e = 1 := by
  simp [eval0, e, u, HomComplex.Cochain.ofHom]
private lemma eval_scalar (a : ℤ) : eval0 (scalar a).1 = a := by
  simp only [scalar_cochain, map_smul, eval_e, smul_eq_mul, mul_one]
private lemma eval_injective : Function.Injective eval0 := by
  intro x y h
  apply HomComplex.Cochain.ext
  intro p q hpq
  have hq : q = p := by omega
  subst q
  by_cases hp : p = 0
  · subst p
    apply ModuleCat.hom_ext; apply LinearMap.ext_ring
    simpa [eval0, u] using h
  · exact (HomologicalComplex.isZero_single_obj_X (.up ℤ) 0 (𝟙_ M) p hp).eq_of_src _ _
private abbrev unitIso : K.homology 0 ≅ ModuleCat.of ℤ ℤ := termIso ≪≫
  LinearEquiv.toModuleIso (LinearEquiv.ofBijective eval0
    ⟨eval_injective, fun a => ⟨(scalar a).1, eval_scalar a⟩⟩)
private abbrev read : K.homology 0 →ₗ[ℤ] ℤ := unitIso.hom.hom
private lemma read_class (f : HomComplex.Cocycle I I 0) :
    read (homComplexClass f) = eval0 f.1 := by
  change eval0 (termIso.hom (homComplexClass f)) = _
  rw [term_class]
private lemma read_scalar (a : ℤ) : read (homComplexClass (scalar a)) = a := by
  rw [read_class, eval_scalar]
private lemma read_injective : Function.Injective read := by
  intro x y h
  have h' := congrArg (fun a : ℤ => unitIso.inv a) h
  simpa only [read, ← ModuleCat.comp_apply, Iso.hom_inv_id, ModuleCat.id_apply] using h'

private abbrev pair (a : ℤ) := coefficientConvolutionDefectHomology (C := I) (coef a) 0 0
private lemma pair_read (a r s : ℤ) :
    read (pair a (homComplexClass (scalar r)) (homComplexClass (scalar s))) =
      (a * a - a) * r * s := by
  rw [coefficientConvolutionDefectHomology_apply, read_class]
  change eval0 (coefficientConvolutionDefect (coef a) (scalar r).1 (scalar s).1) = _
  dsimp only [coef]
  rw [coefficientConvolutionDefect_intScalar, scalar_cochain, scalar_cochain,
    conv_intScalar_left, conv_intScalar_right, unit_product]
  simp only [map_smul, eval_e, smul_eq_mul, mul_one, mul_assoc]
private abbrev post (a : ℤ) (f : HomComplex.Cocycle I I 0) := f.postcomp (coef a)
private lemma post_scalar (a r : ℤ) : post a (scalar r) = scalar (a * r) := by
  apply HomComplex.Cocycle.ext
  change (scalar r).1.comp (HomComplex.Cochain.ofHom (coef a)) (add_zero 0) = _
  simpa only [coef, sourceTargetMap_apply, HomComplex.Cochain.id_comp,
    scalar_cochain, smul_smul]
    using sourceTargetMap_intScalar a (scalar r).1
private lemma post_read (a : ℤ) (f : HomComplex.Cocycle I I 0) :
    read (homComplexClass (post a f)) = a * read (homComplexClass f) := by
  rw [read_class, read_class]
  have h : (post a f).1 = a • f.1 := by
    simpa only [coef, sourceTargetMap_apply, HomComplex.Cochain.id_comp]
      using sourceTargetMap_intScalar a f.1
  rw [h, map_smul, smul_eq_mul]
private abbrev defect (a : ℤ) (f g : HomComplex.Cocycle I I 0) :=
  HomComplex.Cocycle.mk (coefficientConvolutionDefect (coef a) f.1 g.1) 1 rfl
    (coefficientConvolutionDefect_closed (coef a) f.1 g.1 f.2 g.2)
private lemma class_defect (a : ℤ) (f g : HomComplex.Cocycle I I 0) :
    homComplexClass (defect a f g) = pair a (homComplexClass f) (homComplexClass g) :=
  (coefficientConvolutionDefectHomology_apply (coef a) f g).symm

example : read (homComplexClass (scalar 1)) = 1 := read_scalar 1
example : read (pair 2 (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 2 := by
  norm_num [pair_read]
example : pair 2 (homComplexClass (scalar 1)) (homComplexClass (scalar 1)) ≠ 0 := by
  intro h
  have hv := pair_read 2 1 1
  rw [h, map_zero] at hv
  norm_num at hv
example : pair 2 (homComplexClass (scalar 1)) (homComplexClass (scalar 1)) ≠
    homComplexClass (scalar 1) := by
  intro h
  have hv := congrArg read h
  rw [pair_read, read_scalar] at hv
  norm_num at hv
example : read (pair 3 (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 6 := by
  norm_num [pair_read]
example : read (pair 6 (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 30 := by
  norm_num [pair_read]
example : read (pair 0 (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 0 := by
  norm_num [pair_read]
example : read (pair 1 (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 0 := by
  norm_num [pair_read]
example : read (pair (-1) (homComplexClass (scalar 1)) (homComplexClass (scalar 1))) = 2 := by
  norm_num [pair_read]
example : read (pair 2 (homComplexClass (scalar 2)) (homComplexClass (scalar 3))) = 12 := by
  norm_num [pair_read]
example : read (homComplexClass (post 3 (defect 2 (scalar 1) (scalar 1)))) = 6 := by
  rw [post_read, class_defect, pair_read]
  norm_num
example : pair 6 (homComplexClass (scalar 1)) (homComplexClass (scalar 1)) =
    pair 3 (homComplexClass (post 2 (scalar 1))) (homComplexClass (post 2 (scalar 1))) +
      homComplexClass (post 3 (defect 2 (scalar 1) (scalar 1))) := by
  apply read_injective
  rw [map_add, post_scalar, pair_read, pair_read, post_read, class_defect, pair_read]
  norm_num

end MathlibExtTest.TwistingConvolutionDefectUnitHomology

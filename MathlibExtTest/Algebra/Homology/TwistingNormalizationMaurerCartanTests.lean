/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.RingTheory.DifferentialGraded.TwistingCochain
import MathlibExt.Algebra.Homology.ZeroDifferential.Monoidal
import MathlibExt.CategoryTheory.GradedObject.Preadditive
import MathlibExt.CategoryTheory.DGSource.CochainTensorSummands
import Mathlib.Algebra.Category.ModuleCat.Abelian
import Mathlib.Algebra.Category.ModuleCat.Colimits
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Closed
import Mathlib.CategoryTheory.Limits.Pi
import Mathlib.CategoryTheory.Limits.Shapes.Biproducts
import Mathlib.CategoryTheory.Preadditive.Biproducts
import Mathlib.LinearAlgebra.TensorAlgebra.Grading
import Mathlib.Tactic.NormNum
meta import Lean.Elab.Tactic.Omega

/-!
# Normalization does not imply the Maurer–Cartan equation

The target is the free tensor algebra on one rational generator, with its actual
positive grading and zero differential. Its degree-one generator t has a nonzero
degree-two square, detected by the algebra map sending t to 1.

The source has two grouplike degree-zero basis vectors g and h, with coaugmentation g.
The degree-one cochain sends g to zero and h to t. Both normalization equations hold,
while its convolution square sends h to t². Thus normalization alone does not supply
the Maurer–Cartan field of the public TwistingCochain structure.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory HomologicalComplex CochainComplex
open scoped TensorProduct CategoryTheory.Obj

namespace MathlibExtTest.TwistingNormalizationMaurerCartan

private abbrev M := ModuleCat.{0} ℚ
private abbrev G := GradedObject ℤ M
private abbrev H := CochainComplex M ℤ

attribute [local instance] CategoryTheory.pi.hasLimit_of_hasLimit_comp_eval

local instance : ∀ X Y : G, GradedObject.HasTensor X Y := by
  intro X Y
  dsimp only [GradedObject.HasTensor, GradedObject.HasMap]
  intro i
  infer_instance

local instance : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).obj X) := by
  intros
  infer_instance

local instance : ∀ X : M, PreservesColimit (Functor.empty.{0} M)
    ((curriedTensor M).flip.obj X) := by
  intros
  infer_instance

local instance : ∀ X Y Z : G, GradedObject.HasGoodTensor₁₂Tensor X Y Z := by
  intros
  infer_instance

local instance : ∀ X Y Z : G, GradedObject.HasGoodTensorTensor₂₃ X Y Z := by
  intros
  infer_instance

local instance : ∀ W X Y Z : G, GradedObject.HasTensor₄ObjExt W X Y Z := by
  intros
  infer_instance

local instance : MonoidalCategory G := GradedObject.monoidalCategory

private abbrev T := TensorAlgebra ℚ ℚ
private abbrev generator : T := TensorAlgebra.ι ℚ (1 : ℚ)
private abbrev degree (n : ℕ) : Submodule ℚ T :=
  LinearMap.range (TensorAlgebra.ι ℚ : ℚ →ₗ[ℚ] T) ^ n

private def grade (i : ℤ) : Submodule ℚ T :=
  if 0 ≤ i then degree i.toNat else ⊥

private lemma grade_mul (i j : ℤ) {x y : T}
    (hx : x ∈ grade i) (hy : y ∈ grade j) : x * y ∈ grade (i + j) := by
  by_cases hi : 0 ≤ i
  · by_cases hj : 0 ≤ j
    · have hij : 0 ≤ i + j := add_nonneg hi hj
      have hx' : x ∈ degree i.toNat := by simpa only [grade, if_pos hi] using hx
      have hy' : y ∈ degree j.toNat := by simpa only [grade, if_pos hj] using hy
      have hxy := SetLike.mul_mem_graded hx' hy'
      have hnat : (i + j).toNat = i.toNat + j.toNat := by omega
      simpa only [grade, if_pos hij, hnat] using hxy
    · have hy' : y = 0 := (Submodule.mem_bot ℚ).mp (by simpa only [grade, if_neg hj] using hy)
      rw [hy', mul_zero]
      exact (grade (i + j)).zero_mem
  · have hx' : x = 0 := (Submodule.mem_bot ℚ).mp (by simpa only [grade, if_neg hi] using hx)
    rw [hx', zero_mul]
    exact (grade (i + j)).zero_mem

private lemma one_mem_grade : (1 : T) ∈ grade 0 := by
  simpa only [grade, if_pos (le_refl (0 : ℤ)), Int.toNat_zero] using
    (SetLike.one_mem_graded degree)

private lemma generator_mem_grade : generator ∈ grade 1 := by
  have h1 : 0 ≤ (1 : ℤ) := by omega
  simpa [grade, h1, degree, generator] using
    (LinearMap.mem_range_self (TensorAlgebra.ι ℚ : ℚ →ₗ[ℚ] T) (1 : ℚ))

private abbrev t : grade 1 := ⟨generator, generator_mem_grade⟩
private abbrev tSquared : grade 2 :=
  ⟨generator * generator, by simpa using grade_mul 1 1 generator_mem_grade generator_mem_grade⟩

private abbrev evaluateOne : T →ₐ[ℚ] ℚ :=
  TensorAlgebra.lift ℚ (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
private abbrev augmentation : T →ₐ[ℚ] ℚ :=
  TensorAlgebra.lift ℚ (0 : ℚ →ₗ[ℚ] ℚ)

private lemma generator_ne_zero : generator ≠ 0 := by
  intro h
  have he := congrArg evaluateOne h
  norm_num [evaluateOne, generator, TensorAlgebra.lift_ι_apply] at he

private lemma generator_square_ne_zero : generator * generator ≠ 0 := by
  intro h
  have he := congrArg evaluateOne h
  norm_num [evaluateOne, generator, map_mul, TensorAlgebra.lift_ι_apply] at he

private lemma tSquared_ne_zero : tSquared ≠ 0 := by
  intro h
  exact generator_square_ne_zero (congrArg Subtype.val h)

private lemma augmentation_pow (n : ℕ) (x : T) (hx : x ∈ degree n) :
    n ≠ 0 → augmentation x = 0 := by
  induction hx using Submodule.pow_induction_on_left' with
  | algebraMap r =>
    intro hn
    exact (hn rfl).elim
  | add x y n hx hy ihx ihy =>
    intro hn
    rw [map_add, ihx hn, ihy hn, add_zero]
  | mem_mul x hx n y hy ih =>
    intro _
    obtain ⟨z, rfl⟩ := hx
    simp only [map_mul, augmentation, TensorAlgebra.lift_ι_apply,
      LinearMap.zero_apply, zero_mul]

private lemma augmentation_grade {i : ℤ} (hi : i ≠ 0) (x : grade i) :
    augmentation x = 0 := by
  by_cases hn : 0 ≤ i
  · have hx : (x : T) ∈ degree i.toNat := by simpa only [grade, if_pos hn] using x.property
    have hpos : i.toNat ≠ 0 := by omega
    exact augmentation_pow i.toNat x hx hpos
  · have hx : (x : T) = 0 :=
      (Submodule.mem_bot ℚ).mp (by simpa only [grade, if_neg hn] using x.property)
    rw [hx, map_zero]

private abbrev algebraGraded : G := fun i => ModuleCat.of ℚ (grade i)

private abbrev U : G := 𝟙_ G
private abbrev unitCoordinate : U 0 ≅ ModuleCat.of ℚ ℚ :=
  GradedObject.Monoidal.tensorUnit₀

private def mulLinear (i j k : ℤ) (h : i + j = k) :
    grade i →ₗ[ℚ] grade j →ₗ[ℚ] grade k where
  toFun x :=
    { toFun := fun y => ⟨(x : T) * (y : T), by
        simpa only [h] using grade_mul i j x.property y.property⟩
      map_add' := by
        intro y z
        apply Subtype.ext
        exact mul_add (x : T) (y : T) (z : T)
      map_smul' := by
        intro r y
        apply Subtype.ext
        exact mul_smul_comm r (x : T) (y : T) }
  map_add' := by
    intro x y
    apply LinearMap.ext
    intro z
    apply Subtype.ext
    exact add_mul (x : T) (y : T) (z : T)
  map_smul' := by
    intro r x
    apply LinearMap.ext
    intro y
    apply Subtype.ext
    exact smul_mul_assoc r (x : T) (y : T)

private def mulMap (i j k : ℤ) (h : i + j = k) :
    algebraGraded i ⊗ algebraGraded j ⟶ algebraGraded k :=
  ModuleCat.ofHom (TensorProduct.lift (mulLinear i j k h))

private lemma mulMap_tmul (i j k : ℤ) (h : i + j = k)
    (x : grade i) (y : grade j) :
    ((mulMap i j k h).hom (x ⊗ₜ[ℚ] y) : T) = (x : T) * (y : T) := by
  change ((TensorProduct.lift (mulLinear i j k h)) (x ⊗ₜ[ℚ] y) : T) = _
  rw [TensorProduct.lift.tmul]
  rfl

private def gradedMultiplication : algebraGraded ⊗ algebraGraded ⟶ algebraGraded :=
  fun k => GradedObject.Monoidal.tensorObjDesc fun i j h => mulMap i j k h

private lemma gradedMultiplication_summand (i j k : ℤ) (h : i + j = k) :
    GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j k h ≫
      gradedMultiplication k = mulMap i j k h :=
  GradedObject.Monoidal.ι_tensorObjDesc _ i j h

private lemma mulMap_assoc (i j k n : ℤ) (h : i + j + k = n) :
    (mulMap i j (i + j) rfl ▷ algebraGraded k) ≫ mulMap (i + j) k n h =
      (α_ (algebraGraded i) (algebraGraded j) (algebraGraded k)).hom ≫
        (algebraGraded i ◁ mulMap j k (j + k) rfl) ≫
          mulMap i (j + k) n (by omega) := by
  apply ModuleCat.MonoidalCategory.tensor_ext₃'
  intro x y z
  apply Subtype.ext
  change ((x : T) * (y : T)) * (z : T) = (x : T) * ((y : T) * (z : T))
  exact mul_assoc (x : T) (y : T) (z : T)

private lemma multiplication_tensor_right_summand (i j k : ℤ) :
    (GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j (i + j) rfl ▷
        algebraGraded k) ≫ (gradedMultiplication (i + j) ⊗ₘ 𝟙 (algebraGraded k)) =
      mulMap i j (i + j) rfl ▷ algebraGraded k := by
  let a : algebraGraded i ⊗ algebraGraded j ⟶ (algebraGraded ⊗ algebraGraded) (i + j) :=
    GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j (i + j) rfl
  let m : (algebraGraded ⊗ algebraGraded) (i + j) ⟶ algebraGraded (i + j) :=
    gradedMultiplication (i + j)
  have hmul : a ≫ m = mulMap i j (i + j) rfl :=
    gradedMultiplication_summand i j (i + j) rfl
  have ht : (m ⊗ₘ 𝟙 (algebraGraded k)) = m ▷ algebraGraded k :=
    MonoidalCategory.tensorHom_id m (algebraGraded k)
  have hc : (a ▷ algebraGraded k) ≫ (m ▷ algebraGraded k) =
      (a ≫ m) ▷ algebraGraded k :=
    (MonoidalCategory.comp_whiskerRight a m (algebraGraded k)).symm
  change (a ▷ algebraGraded k) ≫ (m ⊗ₘ 𝟙 (algebraGraded k)) = _
  exact (congrArg (fun f : (algebraGraded ⊗ algebraGraded) (i + j) ⊗ algebraGraded k ⟶
      algebraGraded (i + j) ⊗ algebraGraded k => (a ▷ algebraGraded k) ≫ f) ht).trans
    (hc.trans (congrArg (fun f : algebraGraded i ⊗ algebraGraded j ⟶
      algebraGraded (i + j) => f ▷ algebraGraded k) hmul))

private lemma multiplication_tensor_left_summand (i j k : ℤ) :
    (algebraGraded i ◁
        GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded j k (j + k) rfl) ≫
      (𝟙 (algebraGraded i) ⊗ₘ gradedMultiplication (j + k)) =
        algebraGraded i ◁ mulMap j k (j + k) rfl := by
  let a : algebraGraded j ⊗ algebraGraded k ⟶ (algebraGraded ⊗ algebraGraded) (j + k) :=
    GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded j k (j + k) rfl
  let m : (algebraGraded ⊗ algebraGraded) (j + k) ⟶ algebraGraded (j + k) :=
    gradedMultiplication (j + k)
  have hmul : a ≫ m = mulMap j k (j + k) rfl :=
    gradedMultiplication_summand j k (j + k) rfl
  have ht : (𝟙 (algebraGraded i) ⊗ₘ m) = algebraGraded i ◁ m :=
    MonoidalCategory.id_tensorHom (algebraGraded i) m
  have hc : (algebraGraded i ◁ a) ≫ (algebraGraded i ◁ m) =
      algebraGraded i ◁ (a ≫ m) :=
    (MonoidalCategory.whiskerLeft_comp (algebraGraded i) a m).symm
  change (algebraGraded i ◁ a) ≫ (𝟙 (algebraGraded i) ⊗ₘ m) = _
  exact (congrArg (fun f : algebraGraded i ⊗ (algebraGraded ⊗ algebraGraded) (j + k) ⟶
      algebraGraded i ⊗ algebraGraded (j + k) => (algebraGraded i ◁ a) ≫ f) ht).trans
    (hc.trans (congrArg (fun f : algebraGraded j ⊗ algebraGraded k ⟶
      algebraGraded (j + k) => algebraGraded i ◁ f) hmul))

private def oneLinear : ℚ →ₗ[ℚ] grade 0 where
  toFun r := r • (⟨1, one_mem_grade⟩ : grade 0)
  map_add' r s := add_smul r s _
  map_smul' r s := mul_smul r s _

private lemma oneLinear_one : oneLinear 1 = (⟨1, one_mem_grade⟩ : grade 0) := by
  change (1 : ℚ) • (⟨1, one_mem_grade⟩ : grade 0) = _
  exact one_smul ℚ _

private def gradedOne : U ⟶ algebraGraded := fun i =>
  if hi : i = 0 then
    eqToHom (congrArg U hi) ≫ unitCoordinate.hom ≫ ModuleCat.ofHom oneLinear ≫
      eqToHom (congrArg algebraGraded hi.symm)
  else 0

private lemma gradedOne_zero :
    gradedOne 0 = unitCoordinate.hom ≫ ModuleCat.ofHom oneLinear := by
  simp only [gradedOne, dif_pos rfl, eqToHom_refl, Category.id_comp, Category.comp_id]

private lemma one_mul_linear (i : ℤ) :
    (λ_ (algebraGraded i)).inv ≫ ModuleCat.ofHom oneLinear ▷ algebraGraded i ≫
      mulMap 0 i i (zero_add i) = 𝟙 (algebraGraded i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((TensorProduct.lift (mulLinear 0 i i (zero_add i)))
    (oneLinear 1 ⊗ₜ[ℚ] x) : T) = (x : T)
  rw [TensorProduct.lift.tmul]
  change (oneLinear 1 : T) * (x : T) = (x : T)
  exact (congrArg (fun y : T => y * (x : T))
    (congrArg Subtype.val oneLinear_one)).trans (one_mul _)

private lemma mul_one_linear (i : ℤ) :
    (ρ_ (algebraGraded i)).inv ≫ algebraGraded i ◁ ModuleCat.ofHom oneLinear ≫
      mulMap i 0 i (add_zero i) = 𝟙 (algebraGraded i) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  change ((TensorProduct.lift (mulLinear i 0 i (add_zero i)))
    (x ⊗ₜ[ℚ] oneLinear 1) : T) = (x : T)
  rw [TensorProduct.lift.tmul]
  change (x : T) * (oneLinear 1 : T) = (x : T)
  exact (congrArg (fun y : T => (x : T) * y)
    (congrArg Subtype.val oneLinear_one)).trans (mul_one _)

private instance algebraGradedMonObj : MonObj algebraGraded where
  one := gradedOne
  mul := gradedMultiplication
  one_mul := by
    apply (cancel_epi (λ_ algebraGraded).inv).mp
    simp only [Iso.inv_hom_id]
    funext i
    change (GradedObject.Monoidal.leftUnitor algebraGraded).inv i ≫
      (GradedObject.Monoidal.tensorHom gradedOne (𝟙 algebraGraded)) i ≫
        gradedMultiplication i = 𝟙 (algebraGraded i)
    rw [GradedObject.Monoidal.leftUnitor_inv_apply]
    simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
      gradedMultiplication_summand]
    erw [MonoidalCategory.tensorHom_id,
      ← MonoidalCategory.comp_whiskerRight_assoc, gradedOne_zero, Iso.inv_hom_id_assoc]
    exact one_mul_linear i
  mul_one := by
    apply (cancel_epi (ρ_ algebraGraded).inv).mp
    simp only [Iso.inv_hom_id]
    funext i
    change (GradedObject.Monoidal.rightUnitor algebraGraded).inv i ≫
      (GradedObject.Monoidal.tensorHom (𝟙 algebraGraded) gradedOne) i ≫
        gradedMultiplication i = 𝟙 (algebraGraded i)
    rw [GradedObject.Monoidal.rightUnitor_inv_apply]
    simp only [Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
      gradedMultiplication_summand]
    erw [MonoidalCategory.id_tensorHom,
      ← MonoidalCategory.whiskerLeft_comp_assoc, gradedOne_zero, Iso.inv_hom_id_assoc]
    exact mul_one_linear i
  mul_assoc := by
    funext n
    apply GradedObject.Monoidal.tensorObj₃'_ext
    intro i j k h
    change GradedObject.Monoidal.ιTensorObj₃' algebraGraded algebraGraded algebraGraded
      i j k n h ≫ (GradedObject.Monoidal.tensorHom gradedMultiplication
        (𝟙 algebraGraded)) n ≫ gradedMultiplication n =
      GradedObject.Monoidal.ιTensorObj₃' algebraGraded algebraGraded algebraGraded
        i j k n h ≫ (GradedObject.Monoidal.associator
          algebraGraded algebraGraded algebraGraded).hom n ≫
        (GradedObject.Monoidal.tensorHom (𝟙 algebraGraded) gradedMultiplication) n ≫
          gradedMultiplication n
    rw [GradedObject.Monoidal.ιTensorObj₃'_associator_hom_assoc]
    simp only [GradedObject.Monoidal.ιTensorObj₃', GradedObject.Monoidal.ιTensorObj₃,
      Category.assoc, GradedObject.Monoidal.ι_tensorHom_assoc,
      gradedMultiplication_summand]
    let l : algebraGraded (i + j) ⊗ algebraGraded k ⟶ algebraGraded n :=
      mulMap (i + j) k n h
    let r : algebraGraded i ⊗ algebraGraded (j + k) ⟶ algebraGraded n :=
      mulMap i (j + k) n (by omega)
    let a : (algebraGraded i ⊗ algebraGraded j) ⊗ algebraGraded k ⟶
        algebraGraded i ⊗ (algebraGraded j ⊗ algebraGraded k) :=
      (α_ (algebraGraded i) (algebraGraded j) (algebraGraded k)).hom
    let il : (algebraGraded i ⊗ algebraGraded j) ⊗ algebraGraded k ⟶
        (algebraGraded ⊗ algebraGraded) (i + j) ⊗ algebraGraded k :=
      GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j (i + j) rfl ▷
        algebraGraded k
    let ml : (algebraGraded ⊗ algebraGraded) (i + j) ⊗ algebraGraded k ⟶
        algebraGraded (i + j) ⊗ algebraGraded k :=
      gradedMultiplication (i + j) ⊗ₘ 𝟙 (algebraGraded k)
    let ir : algebraGraded i ⊗ (algebraGraded j ⊗ algebraGraded k) ⟶
        algebraGraded i ⊗ (algebraGraded ⊗ algebraGraded) (j + k) :=
      algebraGraded i ◁
        GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded j k (j + k) rfl
    let mr : algebraGraded i ⊗ (algebraGraded ⊗ algebraGraded) (j + k) ⟶
        algebraGraded i ⊗ algebraGraded (j + k) :=
      𝟙 (algebraGraded i) ⊗ₘ gradedMultiplication (j + k)
    have hl : il ≫ ml = mulMap i j (i + j) rfl ▷ algebraGraded k :=
      multiplication_tensor_right_summand i j k
    have hr : ir ≫ mr = algebraGraded i ◁ mulMap j k (j + k) rfl :=
      multiplication_tensor_left_summand i j k
    have hleft : il ≫ ml ≫ l =
        (mulMap i j (i + j) rfl ▷ algebraGraded k) ≫ l :=
      (Category.assoc il ml l).symm.trans
        (congrArg (fun f : (algebraGraded i ⊗ algebraGraded j) ⊗ algebraGraded k ⟶
          algebraGraded (i + j) ⊗ algebraGraded k => f ≫ l) hl)
    have hright : ir ≫ mr ≫ r =
        (algebraGraded i ◁ mulMap j k (j + k) rfl) ≫ r :=
      (Category.assoc ir mr r).symm.trans
        (congrArg (fun f : algebraGraded i ⊗ (algebraGraded j ⊗ algebraGraded k) ⟶
          algebraGraded i ⊗ algebraGraded (j + k) => f ≫ r) hr)
    change il ≫ ml ≫ l = a ≫ ir ≫ mr ≫ r
    exact hleft.trans ((mulMap_assoc i j k n h).trans
      (congrArg (fun f : algebraGraded i ⊗ (algebraGraded j ⊗ algebraGraded k) ⟶
        algebraGraded n => a ≫ f) hright.symm))

private abbrev algebraMonoid : Mon H :=
  (HomologicalComplex.ZeroDifferential.Monoidal.monoidFunctor (V := M)
    (c := ComplexShape.up ℤ)).obj (Mon.mk algebraGraded)
private abbrev A : H := algebraMonoid.X
private instance : MonObj A := algebraMonoid.mon

private lemma reconstructed_mul_summand (i j k : ℤ) (h : i + j = k) :
    ιTensorObj A A i j k h ≫ (MonObj.mul (X := A)).f k = mulMap i j k h := by
  change ιTensorObj A A i j k h ≫
    ((Functor.LaxMonoidal.μ (HomologicalComplex.zeroDifferentialFunctor (C := M) (ComplexShape.up ℤ))
      algebraGraded algebraGraded).f k ≫ gradedMultiplication k) = _
  erw [ZeroDifferential.Monoidal.zeroDifferentialFunctor_mu_f, Category.id_comp]
  exact gradedMultiplication_summand i j k h

private def augmentationLinear : grade 0 →ₗ[ℚ] ℚ :=
  augmentation.toLinearMap.domRestrict (grade 0)

private def gradedAugmentation : algebraGraded ⟶ U := fun i =>
  if hi : i = 0 then
    eqToHom (congrArg algebraGraded hi) ≫ ModuleCat.ofHom augmentationLinear ≫
      unitCoordinate.inv ≫ eqToHom (congrArg U hi.symm)
  else 0

private lemma gradedAugmentation_zero :
    gradedAugmentation 0 = ModuleCat.ofHom augmentationLinear ≫ unitCoordinate.inv := by
  simp only [gradedAugmentation, dif_pos rfl, eqToHom_refl,
    Category.id_comp, Category.comp_id]

private lemma unit_target_unique {X : M} (i : ℤ) (hi : i ≠ 0)
    (f g : X ⟶ U i) : f = g := by
  have hzero : 𝟙 (U i) = 0 :=
    (GradedObject.Monoidal.isInitialTensorUnitApply i hi).hom_ext _ _
  calc
    f = f ≫ 𝟙 (U i) := (Category.comp_id f).symm
    _ = f ≫ 0 := congrArg (fun h => f ≫ h) hzero
    _ = 0 := CategoryTheory.Limits.comp_zero
    _ = g ≫ 0 := CategoryTheory.Limits.comp_zero.symm
    _ = g ≫ 𝟙 (U i) := congrArg (fun h => g ≫ h) hzero.symm
    _ = g := Category.comp_id g

private lemma gradedUnit_mul_summand :
    GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl ≫ (MonObj.mul (X := U)) 0 =
      unitCoordinate.hom ▷ U 0 ≫ (λ_ (U 0)).hom := by
  exact GradedObject.ι_mapBifunctorLeftUnitor_hom_apply (curriedTensor M)
    (𝟙_ M) (leftUnitorNatIso M) (fun p : ℤ × ℤ => p.1 + p.2) zero_add U 0

private lemma gradedUnit_mul_value (a b : ℚ) :
    unitCoordinate.hom.hom
      ((GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl ≫
        (MonObj.mul (X := U)) 0).hom
          (unitCoordinate.inv.hom a ⊗ₜ[ℚ] unitCoordinate.inv.hom b)) = a * b := by
  rw [gradedUnit_mul_summand]
  change unitCoordinate.hom.hom (a • unitCoordinate.inv.hom b) = a * b
  rw [map_smul, unitCoordinate.inv_hom_id_apply]
  rfl

private lemma one_augmentation_linear :
    ModuleCat.ofHom oneLinear ≫ ModuleCat.ofHom augmentationLinear =
      𝟙 (ModuleCat.of ℚ ℚ) := by
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro r
  change augmentation (r • (1 : T)) = r
  simp only [map_smul, map_one, smul_eq_mul, mul_one]

private instance gradedAugmentationIsMonHom : IsMonHom gradedAugmentation where
  one_hom := by
    funext i
    by_cases hi : i = 0
    · subst i
      change gradedOne 0 ≫ gradedAugmentation 0 = 𝟙 (U 0)
      rw [gradedOne_zero, gradedAugmentation_zero]
      simp only [Category.assoc]
      rw [← Category.assoc (ModuleCat.ofHom oneLinear), one_augmentation_linear,
        Category.id_comp, Iso.hom_inv_id]
    · exact (GradedObject.Monoidal.isInitialTensorUnitApply i hi).hom_ext _ _
  mul_hom := by
    funext n
    by_cases hn : n = 0
    · subst n
      apply GradedObject.Monoidal.tensorObj_ext
      intro i j hij
      change GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j 0 hij ≫
          (gradedMultiplication 0 ≫ gradedAugmentation 0) =
        GradedObject.Monoidal.ιTensorObj algebraGraded algebraGraded i j 0 hij ≫
          (GradedObject.Monoidal.tensorHom gradedAugmentation gradedAugmentation 0 ≫
            (MonObj.mul (X := U)) 0)
      erw [← Category.assoc, gradedMultiplication_summand,
        GradedObject.Monoidal.ι_tensorHom_assoc]
      by_cases hi : i = 0
      · subst i
        have hj : j = 0 := by omega
        subst j
        apply (cancel_mono unitCoordinate.hom).mp
        apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        rw [gradedAugmentation_zero]
        change unitCoordinate.hom.hom
          (unitCoordinate.inv.hom (augmentation ((x : T) * (y : T)))) =
            unitCoordinate.hom.hom
              ((GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl ≫
                (MonObj.mul (X := U)) 0).hom
                  (unitCoordinate.inv.hom (augmentation x) ⊗ₜ[ℚ]
                    unitCoordinate.inv.hom (augmentation y)))
        rw [unitCoordinate.inv_hom_id_apply, gradedUnit_mul_value, map_mul]
      · apply ModuleCat.MonoidalCategory.tensor_ext
        intro x y
        by_cases hneg : i < 0
        · have hx : x = 0 := by
            apply Subtype.ext
            exact (Submodule.mem_bot ℚ).mp (by simpa [grade, not_le.mpr hneg] using x.property)
          subst x
          simp only [TensorProduct.zero_tmul, map_zero]
        · have hjneg : j < 0 := by omega
          have hy : y = 0 := by
            apply Subtype.ext
            exact (Submodule.mem_bot ℚ).mp (by simpa [grade, not_le.mpr hjneg] using y.property)
          subst y
          simp only [TensorProduct.tmul_zero, map_zero]
    · exact unit_target_unique n hn _ _

private abbrev reconstruction : G ⥤ H :=
  HomologicalComplex.zeroDifferentialFunctor (C := M) (ComplexShape.up ℤ)

private def aug : A ⟶ 𝟙_ H :=
  reconstruction.map gradedAugmentation ≫ Functor.OplaxMonoidal.η reconstruction

private instance augIsMonHom : IsMonHom aug := by
  letI : IsMonHom (reconstruction.map gradedAugmentation) := inferInstance
  letI : IsMonHom (Functor.LaxMonoidal.ε reconstruction) := inferInstance
  letI : IsMonHom (Functor.Monoidal.εIso reconstruction).hom := by
    change IsMonHom (Functor.LaxMonoidal.ε reconstruction)
    infer_instance
  letI : IsMonHom (Functor.OplaxMonoidal.η reconstruction) := by
    change IsMonHom (Functor.Monoidal.εIso reconstruction).inv
    infer_instance
  change IsMonHom (reconstruction.map gradedAugmentation ≫
    Functor.OplaxMonoidal.η reconstruction)
  infer_instance

private lemma aug_one_component : aug.f 1 = 0 := by
  change gradedAugmentation 1 ≫ (Functor.OplaxMonoidal.η reconstruction).f 1 = 0
  have h1 : (1 : ℤ) ≠ 0 := by omega
  simp only [gradedAugmentation, dif_neg h1]
  exact CategoryTheory.Limits.zero_comp

private instance unitGradedComonObj : ComonObj U := ComonObj.instTensorUnit G

private instance unitGradedBinaryProduct : HasBinaryProduct U U := by
  let D : Discrete WalkingPair ⥤ (ℤ → M) := pair U U
  letI instUnitGradedEvaluatedLimits :
      ∀ n : ℤ, HasLimit (D ⋙ CategoryTheory.Pi.eval (fun _ : ℤ => M) n) := by
    intro n
    infer_instance
  change HasLimit D
  exact CategoryTheory.pi.hasLimit_of_hasLimit_comp_eval (F := D)

private instance unitGradedBinaryBiproduct : HasBinaryBiproduct U U :=
  HasBinaryBiproduct.of_hasBinaryProduct U U

private abbrev coalgebraGraded : G := biprod U U
private abbrev leftInjection : U ⟶ coalgebraGraded := biprod.inl
private abbrev rightInjection : U ⟶ coalgebraGraded := biprod.inr

private def gradedCounit : coalgebraGraded ⟶ U := biprod.desc (𝟙 U) (𝟙 U)
private def gradedComultiplication : coalgebraGraded ⟶ coalgebraGraded ⊗ coalgebraGraded :=
  biprod.desc
    (ComonObj.comul (X := U) ≫ (leftInjection ⊗ₘ leftInjection))
    (ComonObj.comul (X := U) ≫ (rightInjection ⊗ₘ rightInjection))

private lemma leftInjection_counit : leftInjection ≫ gradedCounit = 𝟙 U :=
  biprod.inl_desc _ _
private lemma rightInjection_counit : rightInjection ≫ gradedCounit = 𝟙 U :=
  biprod.inr_desc _ _
private lemma leftInjection_comul :
    leftInjection ≫ gradedComultiplication =
      ComonObj.comul (X := U) ≫ (leftInjection ⊗ₘ leftInjection) :=
  biprod.inl_desc _ _
private lemma rightInjection_comul :
    rightInjection ≫ gradedComultiplication =
      ComonObj.comul (X := U) ≫ (rightInjection ⊗ₘ rightInjection) :=
  biprod.inr_desc _ _

private lemma unit_comul_right : ComonObj.comul (X := U) = (ρ_ U).inv := by
  change (λ_ U).inv = (ρ_ U).inv
  monoidal_coherence

private lemma left_counit_after_injection (f : U ⟶ coalgebraGraded)
    (hc : f ≫ gradedCounit = 𝟙 U)
    (hd : f ≫ gradedComultiplication = ComonObj.comul (X := U) ≫ (f ⊗ₘ f)) :
    (f ≫ gradedComultiplication) ≫ gradedCounit ▷ coalgebraGraded =
      f ≫ (λ_ coalgebraGraded).inv := by
  rw [hd, Category.assoc, ← MonoidalCategory.tensorHom_id,
    MonoidalCategory.tensorHom_comp_tensorHom, hc, Category.comp_id,
    MonoidalCategory.id_tensorHom]
  change (λ_ U).inv ≫ U ◁ f = f ≫ (λ_ coalgebraGraded).inv
  exact ((leftUnitorNatIso G).inv.naturality f).symm

private lemma right_counit_after_injection (f : U ⟶ coalgebraGraded)
    (hc : f ≫ gradedCounit = 𝟙 U)
    (hd : f ≫ gradedComultiplication = ComonObj.comul (X := U) ≫ (f ⊗ₘ f)) :
    (f ≫ gradedComultiplication) ≫ coalgebraGraded ◁ gradedCounit =
      f ≫ (ρ_ coalgebraGraded).inv := by
  rw [hd, Category.assoc, ← MonoidalCategory.id_tensorHom,
    MonoidalCategory.tensorHom_comp_tensorHom, hc, Category.comp_id,
    MonoidalCategory.tensorHom_id, unit_comul_right]
  exact ((rightUnitorNatIso G).inv.naturality f).symm

private lemma coassoc_after_injection (f : U ⟶ coalgebraGraded)
    (hd : f ≫ gradedComultiplication = ComonObj.comul (X := U) ≫ (f ⊗ₘ f)) :
    (f ≫ gradedComultiplication) ≫ coalgebraGraded ◁ gradedComultiplication =
      (f ≫ gradedComultiplication) ≫ gradedComultiplication ▷ coalgebraGraded ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom := by
  let d : U ⟶ U ⊗ U := ComonObj.comul (X := U)
  let m : coalgebraGraded ⟶ coalgebraGraded ⊗ coalgebraGraded :=
    gradedComultiplication
  change (f ≫ m) ≫ coalgebraGraded ◁ m =
    (f ≫ m) ≫ m ▷ coalgebraGraded ≫
      (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom
  have hd' : f ≫ m = d ≫ (f ⊗ₘ f) := hd
  have hright : (f ⊗ₘ f) ≫ coalgebraGraded ◁ m = f ⊗ₘ (f ≫ m) := by
    rw [← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  have hsplitRight : f ⊗ₘ (d ≫ (f ⊗ₘ f)) =
      (U ◁ d) ≫ (f ⊗ₘ (f ⊗ₘ f)) := by
    rw [← MonoidalCategory.id_tensorHom,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hassoc : d ≫ U ◁ d =
      d ≫ d ▷ U ≫ (α_ U U U).hom := ComonObj.comul_assoc (X := U)
  have hnatural : (α_ U U U).hom ≫ (f ⊗ₘ (f ⊗ₘ f)) =
      ((f ⊗ₘ f) ⊗ₘ f) ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom :=
    (MonoidalCategory.associator_naturality f f f).symm
  have hsplitLeft : (d ▷ U) ≫ ((f ⊗ₘ f) ⊗ₘ f) =
      (d ≫ (f ⊗ₘ f)) ⊗ₘ f := by
    rw [← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.id_comp]
  have hleft : (f ⊗ₘ f) ≫ m ▷ coalgebraGraded = (f ≫ m) ⊗ₘ f := by
    rw [← MonoidalCategory.tensorHom_id,
      MonoidalCategory.tensorHom_comp_tensorHom, Category.comp_id]
  calc
    (f ≫ m) ≫ coalgebraGraded ◁ m =
        d ≫ (f ⊗ₘ f) ≫ coalgebraGraded ◁ m := by
      rw [hd', Category.assoc]
    _ = d ≫ (f ⊗ₘ (f ≫ m)) := congrArg (fun q => d ≫ q) hright
    _ = d ≫ (f ⊗ₘ (d ≫ (f ⊗ₘ f))) :=
      congrArg (fun q => d ≫ (f ⊗ₘ q)) hd'
    _ = d ≫ U ◁ d ≫ (f ⊗ₘ (f ⊗ₘ f)) := by
      rw [hsplitRight]
    _ = (d ≫ U ◁ d) ≫ (f ⊗ₘ (f ⊗ₘ f)) :=
      (Category.assoc _ _ _).symm
    _ = (d ≫ d ▷ U ≫ (α_ U U U).hom) ≫
        (f ⊗ₘ (f ⊗ₘ f)) :=
      congrArg (fun q => q ≫ (f ⊗ₘ (f ⊗ₘ f))) hassoc
    _ = d ≫ d ▷ U ≫ (α_ U U U).hom ≫
        (f ⊗ₘ (f ⊗ₘ f)) := by simp only [Category.assoc]
    _ = d ≫ d ▷ U ≫ ((f ⊗ₘ f) ⊗ₘ f) ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom := by
      rw [hnatural]
    _ = d ≫ ((d ≫ (f ⊗ₘ f)) ⊗ₘ f) ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom := by
      exact congrArg (fun q => d ≫ q)
        ((Category.assoc (d ▷ U) ((f ⊗ₘ f) ⊗ₘ f)
          (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom).symm.trans
          (congrArg (fun q => q ≫
            (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom) hsplitLeft))
    _ = d ≫ ((f ≫ m) ⊗ₘ f) ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom :=
      congrArg (fun q => d ≫ (q ⊗ₘ f) ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom) hd'.symm
    _ = (d ≫ (f ⊗ₘ f)) ≫ m ▷ coalgebraGraded ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom := by
      have hc : d ≫ ((f ≫ m) ⊗ₘ f) =
          d ≫ ((f ⊗ₘ f) ≫ m ▷ coalgebraGraded) :=
        congrArg (fun q => d ≫ q) hleft.symm
      exact (congrArg (fun q => q ≫
          (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom) hc).trans
        (by simp only [Category.assoc])
    _ = (f ≫ m) ≫ m ▷ coalgebraGraded ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom :=
      congrArg (fun q => q ≫ m ▷ coalgebraGraded ≫
        (α_ coalgebraGraded coalgebraGraded coalgebraGraded).hom) hd'.symm

private instance coalgebraGradedComonObj : ComonObj coalgebraGraded where
  counit := gradedCounit
  comul := gradedComultiplication
  counit_comul := by
    apply biprod.hom_ext'
    · simpa only [Category.assoc] using
        left_counit_after_injection leftInjection leftInjection_counit leftInjection_comul
    · simpa only [Category.assoc] using
        left_counit_after_injection rightInjection rightInjection_counit rightInjection_comul
  comul_counit := by
    apply biprod.hom_ext'
    · simpa only [Category.assoc] using
        right_counit_after_injection leftInjection leftInjection_counit leftInjection_comul
    · simpa only [Category.assoc] using
        right_counit_after_injection rightInjection rightInjection_counit rightInjection_comul
  comul_assoc := by
    apply biprod.hom_ext'
    · simpa only [Category.assoc] using coassoc_after_injection leftInjection leftInjection_comul
    · simpa only [Category.assoc] using coassoc_after_injection rightInjection rightInjection_comul

private instance leftInjectionIsComonHom : IsComonHom leftInjection where
  hom_counit := leftInjection_counit
  hom_comul := leftInjection_comul
private instance rightInjectionIsComonHom : IsComonHom rightInjection where
  hom_counit := rightInjection_counit
  hom_comul := rightInjection_comul

private abbrev coalgebraObject : Comon H := reconstruction.mapComon.obj (Comon.mk coalgebraGraded)
private abbrev C : H := coalgebraObject.X
private instance coalgebraObjectComonObj : ComonObj C := coalgebraObject.comon
private abbrev reconstructedUnit : Comon H := reconstruction.mapComon.obj (Comon.trivial G)
private instance reconstructedUnitComonObj : ComonObj (reconstruction.obj U) :=
  reconstructedUnit.comon
private instance inputUnitComonObj : ComonObj (𝟙_ H) := ComonObj.instTensorUnit H

private instance reconstructionUnitIsComonHom :
    IsComonHom (Functor.OplaxMonoidal.η reconstruction) where
  hom_counit := by
    change Functor.OplaxMonoidal.η reconstruction ≫ 𝟙 (𝟙_ H) =
      reconstruction.map (𝟙 U) ≫ Functor.OplaxMonoidal.η reconstruction
    have hid : reconstruction.map (𝟙 U) = 𝟙 (reconstruction.obj U) :=
      reconstruction.map_id U
    exact (Category.comp_id _).trans
      ((Category.id_comp _).symm.trans
        (congrArg (fun q => q ≫ Functor.OplaxMonoidal.η reconstruction) hid.symm))
  hom_comul := by
    change Functor.OplaxMonoidal.η reconstruction ≫ (λ_ (𝟙_ H)).inv =
      (reconstruction.map (λ_ U).inv ≫
        Functor.OplaxMonoidal.δ reconstruction U U) ≫
          (Functor.OplaxMonoidal.η reconstruction ⊗ₘ Functor.OplaxMonoidal.η reconstruction)
    calc
      Functor.OplaxMonoidal.η reconstruction ≫ (λ_ (𝟙_ H)).inv =
          (λ_ (reconstruction.obj U)).inv ≫
            (𝟙_ H) ◁ Functor.OplaxMonoidal.η reconstruction :=
        (leftUnitorNatIso H).inv.naturality _
      _ = reconstruction.map (λ_ U).inv ≫
          Functor.OplaxMonoidal.δ reconstruction U U ≫
            Functor.OplaxMonoidal.η reconstruction ▷ reconstruction.obj U ≫
              (𝟙_ H) ◁ Functor.OplaxMonoidal.η reconstruction := by
        rw [Functor.OplaxMonoidal.left_unitality]
        simp only [Category.assoc]
      _ = _ := by
        rw [MonoidalCategory.tensorHom_def]
        simp only [Category.assoc]

private def coaug : 𝟙_ H ⟶ C :=
  Functor.LaxMonoidal.ε reconstruction ≫ reconstruction.map leftInjection

private instance coaugIsComonHom : IsComonHom coaug := by
  let e : reconstruction.obj U ≅ 𝟙_ H :=
    (Functor.Monoidal.εIso reconstruction).symm
  letI instReconstructionUnitComonHom : IsComonHom e.hom := reconstructionUnitIsComonHom
  letI instReconstructionUnitInverseComonHom : IsComonHom e.inv := inferInstance
  letI instReconstructionUnitMapComonHom :
      IsComonHom (Functor.LaxMonoidal.ε reconstruction) := by
    change IsComonHom e.inv
    infer_instance
  letI instActualReconstructedCoalgebra : ComonObj (reconstruction.obj coalgebraGraded) :=
    coalgebraObject.comon
  letI instReconstructedLeftInjection : IsComonHom (reconstruction.map leftInjection) :=
    Functor.map.instIsComon_Hom reconstruction leftInjection
  change IsComonHom (Functor.LaxMonoidal.ε reconstruction ≫
    reconstruction.map leftInjection)
  infer_instance

private instance reconstructionAdditive : reconstruction.Additive where
  map_add := by intros; rfl

private abbrev rightProjection : C ⟶ reconstruction.obj U :=
  reconstruction.map (biprod.snd : coalgebraGraded ⟶ U)
private abbrev inputUnitCoordinate : (𝟙_ H).X 0 ≅ ModuleCat.of ℚ ℚ :=
  singleObjXSelf (ComplexShape.up ℤ) 0 (ModuleCat.of ℚ ℚ)
private abbrev unitPoint : (reconstruction.obj U).X 0 := unitCoordinate.inv.hom 1
private def g : C.X 0 := coaug.f 0 (inputUnitCoordinate.inv.hom 1)
private def h : C.X 0 := (reconstruction.map rightInjection).f 0 unitPoint

private lemma coaug_rightProjection : coaug ≫ rightProjection = 0 := by
  change (Functor.LaxMonoidal.ε reconstruction ≫ reconstruction.map leftInjection) ≫
    reconstruction.map (biprod.snd : coalgebraGraded ⟶ U) = 0
  rw [Category.assoc, ← Functor.map_comp, biprod.inl_snd,
    Functor.map_zero, CategoryTheory.Limits.comp_zero]

private lemma rightProjection_h : (rightProjection.f 0).hom h = unitPoint := by
  have hc : reconstruction.map rightInjection ≫ rightProjection =
      𝟙 (reconstruction.obj U) := by
    change reconstruction.map rightInjection ≫
      reconstruction.map (biprod.snd : coalgebraGraded ⟶ U) = _
    rw [← Functor.map_comp, biprod.inr_snd]
    exact reconstruction.map_id U
  have hi := congrArg (fun f : reconstruction.obj U ⟶ reconstruction.obj U => f.f 0) hc
  have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi) unitPoint
  change (rightProjection.f 0).hom
    (((reconstruction.map rightInjection).f 0).hom unitPoint) = unitPoint at hv
  exact hv

private lemma rightProjection_g : (rightProjection.f 0).hom g = 0 := by
  have hi := congrArg (fun f : 𝟙_ H ⟶ reconstruction.obj U => f.f 0) coaug_rightProjection
  have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi)
    (inputUnitCoordinate.inv.hom (1 : ℚ))
  change (rightProjection.f 0).hom
    ((coaug.f 0).hom (inputUnitCoordinate.inv.hom 1)) = 0 at hv
  exact hv

private lemma unitPoint_ne_zero : unitPoint ≠ 0 := by
  intro hz
  have he := congrArg unitCoordinate.hom.hom hz
  have hinv : unitCoordinate.hom.hom unitPoint = (1 : ℚ) :=
    ModuleCat.hom_inv_apply unitCoordinate 1
  have hzero : unitCoordinate.hom.hom (0 : (reconstruction.obj U).X 0) = 0 :=
    unitCoordinate.hom.hom.map_zero
  have h : (1 : ℚ) = 0 := hinv.symm.trans (he.trans hzero)
  exact one_ne_zero h

private lemma g_ne_h : g ≠ h := by
  intro he
  have hp := congrArg (rightProjection.f 0).hom he
  rw [rightProjection_g, rightProjection_h] at hp
  exact unitPoint_ne_zero hp.symm

private lemma h_ne_zero : h ≠ 0 := by
  intro hz
  have hp := congrArg (rightProjection.f 0).hom hz
  rw [rightProjection_h, map_zero] at hp
  exact unitPoint_ne_zero hp

private lemma g_ne_zero : g ≠ 0 := by
  intro hz
  have hc : coaug ≫ ComonObj.counit (X := C) = 𝟙 (𝟙_ H) :=
    IsComonHom.hom_counit coaug
  have hi := congrArg (fun f : 𝟙_ H ⟶ 𝟙_ H => f.f 0) hc
  have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi)
    (inputUnitCoordinate.inv.hom (1 : ℚ))
  change ((ComonObj.counit (X := C)).f 0).hom g =
    inputUnitCoordinate.inv.hom 1 at hv
  have hp : inputUnitCoordinate.inv.hom (1 : ℚ) = 0 := by
    rw [hz, map_zero] at hv
    exact hv.symm
  have hs := congrArg inputUnitCoordinate.hom.hom hp
  rw [ModuleCat.hom_inv_apply, map_zero] at hs
  norm_num at hs

private lemma input_unit_comul_value :
    ((ComonObj.comul (X := 𝟙_ H)).f 0).hom (inputUnitCoordinate.inv.hom 1) =
      (ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl).hom
        (inputUnitCoordinate.inv.hom 1 ⊗ₜ[ℚ] inputUnitCoordinate.inv.hom 1) := by
  have hc : (ComonObj.comul (X := 𝟙_ H)).f 0 =
      (λ_ ((𝟙_ H).X 0)).inv ≫ inputUnitCoordinate.inv ▷ (𝟙_ H).X 0 ≫
        ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl := by
    change (HomologicalComplex.leftUnitor' (𝟙_ H)).inv 0 = _
    exact HomologicalComplex.leftUnitor'_inv (𝟙_ H) 0
  rw [hc]
  rfl

private lemma comul_g :
    ((ComonObj.comul (X := C)).f 0).hom g =
      (ιTensorObj C C 0 0 0 rfl).hom (g ⊗ₜ[ℚ] g) := by
  let dC : C.X 0 ⟶ (C ⊗ C).X 0 := (ComonObj.comul (X := C)).f 0
  let dI : (𝟙_ H).X 0 ⟶ ((𝟙_ H) ⊗ (𝟙_ H)).X 0 :=
    (ComonObj.comul (X := 𝟙_ H)).f 0
  let f : (𝟙_ H).X 0 ⟶ C.X 0 := coaug.f 0
  let tmap : ((𝟙_ H) ⊗ (𝟙_ H)).X 0 ⟶ (C ⊗ C).X 0 :=
    (MonoidalCategory.tensorHom coaug coaug).f 0
  have hc : f ≫ dC = dI ≫ tmap := by
    have h := congrArg (fun q : 𝟙_ H ⟶ C ⊗ C => q.f 0)
      (IsComonHom.hom_comul coaug)
    change f ≫ dC = dI ≫ tmap at h
    exact h
  have hi : ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl ≫ tmap =
      (f ⊗ₘ f) ≫ ιTensorObj C C 0 0 0 rfl := by
    change ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl ≫ (coaug ⊗ₘ coaug).f 0 =
      (coaug.f 0 ⊗ₘ coaug.f 0) ≫ ιTensorObj C C 0 0 0 rfl
    rw [HomologicalComplex.tensorHom_eq_mapBifunctorMap (c := ComplexShape.up ℤ)]
    exact HomologicalComplex.ι_tensorHom coaug coaug 0 0 0 rfl
  change dC.hom g = _
  calc
    dC.hom g = tmap.hom (dI.hom (inputUnitCoordinate.inv.hom 1)) := by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hc)
        (inputUnitCoordinate.inv.hom (1 : ℚ))
      change dC.hom (f.hom (inputUnitCoordinate.inv.hom 1)) =
        tmap.hom (dI.hom (inputUnitCoordinate.inv.hom 1)) at h
      exact h
    _ = tmap.hom
        ((ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl).hom
          (inputUnitCoordinate.inv.hom 1 ⊗ₜ[ℚ] inputUnitCoordinate.inv.hom 1)) :=
      congrArg tmap.hom input_unit_comul_value
    _ = (ιTensorObj C C 0 0 0 rfl).hom (g ⊗ₜ[ℚ] g) := by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi)
        (inputUnitCoordinate.inv.hom 1 ⊗ₜ[ℚ] inputUnitCoordinate.inv.hom 1)
      change tmap.hom
          ((ιTensorObj (𝟙_ H) (𝟙_ H) 0 0 0 rfl).hom
            (inputUnitCoordinate.inv.hom 1 ⊗ₜ[ℚ] inputUnitCoordinate.inv.hom 1)) =
        (ιTensorObj C C 0 0 0 rfl).hom
          (TensorProduct.map f.hom f.hom
            (inputUnitCoordinate.inv.hom 1 ⊗ₜ[ℚ] inputUnitCoordinate.inv.hom 1)) at h
      rw [TensorProduct.map_tmul] at h
      exact h

private lemma gradedUnit_comul_value :
    ((ComonObj.comul (X := U)) 0).hom unitPoint =
      (GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl).hom
        (unitPoint ⊗ₜ[ℚ] unitPoint) := by
  change ((GradedObject.Monoidal.leftUnitor U).inv 0).hom unitPoint = _
  rw [GradedObject.Monoidal.leftUnitor_inv_apply]
  change (GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl).hom
    (unitCoordinate.inv.hom 1 ⊗ₜ[ℚ] unitPoint) = _
  rfl

private lemma comul_h :
    ((ComonObj.comul (X := C)).f 0).hom h =
      (ιTensorObj C C 0 0 0 rfl).hom (h ⊗ₜ[ℚ] h) := by
  let d : coalgebraGraded 0 ⟶ (coalgebraGraded ⊗ coalgebraGraded) 0 :=
    gradedComultiplication 0
  let r : U 0 ⟶ coalgebraGraded 0 := rightInjection 0
  let dU : U 0 ⟶ (U ⊗ U) 0 := (ComonObj.comul (X := U)) 0
  let tmap : (U ⊗ U) 0 ⟶ (coalgebraGraded ⊗ coalgebraGraded) 0 :=
    GradedObject.Monoidal.tensorHom rightInjection rightInjection 0
  have hc : (ComonObj.comul (X := C)).f 0 = d := by
    have hδ : (Functor.OplaxMonoidal.δ reconstruction
        coalgebraGraded coalgebraGraded).f 0 =
        𝟙 ((coalgebraGraded ⊗ coalgebraGraded) 0) :=
      ZeroDifferential.Monoidal.zeroDifferentialFunctor_delta_f
        coalgebraGraded coalgebraGraded 0
    change d ≫ (Functor.OplaxMonoidal.δ reconstruction
      coalgebraGraded coalgebraGraded).f 0 = d
    exact (congrArg (fun q => d ≫ q) hδ).trans (Category.comp_id d)
  have hi : r ≫ d = dU ≫ tmap := by
    have h := congrArg (fun q : U ⟶ coalgebraGraded ⊗ coalgebraGraded => q 0)
      rightInjection_comul
    change r ≫ d = dU ≫ tmap at h
    exact h
  have ht : GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl ≫ tmap =
      (r ⊗ₘ r) ≫ GradedObject.Monoidal.ιTensorObj
        coalgebraGraded coalgebraGraded 0 0 0 rfl :=
    GradedObject.Monoidal.ι_tensorHom rightInjection rightInjection 0 0 0 rfl
  have hvalue : d.hom (r.hom unitPoint) =
      tmap.hom (dU.hom unitPoint) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hi) unitPoint
    exact h
  have hunit : dU.hom unitPoint =
      (GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl).hom
        (unitPoint ⊗ₜ[ℚ] unitPoint) := gradedUnit_comul_value
  have htensor : tmap.hom
      ((GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl).hom
        (unitPoint ⊗ₜ[ℚ] unitPoint)) =
      (GradedObject.Monoidal.ιTensorObj coalgebraGraded coalgebraGraded 0 0 0 rfl).hom
        (r.hom unitPoint ⊗ₜ[ℚ] r.hom unitPoint) := by
    have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom ht)
      (unitPoint ⊗ₜ[ℚ] unitPoint)
    change tmap.hom
        ((GradedObject.Monoidal.ιTensorObj U U 0 0 0 rfl).hom
          (unitPoint ⊗ₜ[ℚ] unitPoint)) =
      (GradedObject.Monoidal.ιTensorObj coalgebraGraded coalgebraGraded 0 0 0 rfl).hom
        (TensorProduct.map r.hom r.hom (unitPoint ⊗ₜ[ℚ] unitPoint)) at h
    rw [TensorProduct.map_tmul] at h
    exact h
  rw [hc]
  change d.hom (r.hom unitPoint) =
    (GradedObject.Monoidal.ιTensorObj coalgebraGraded coalgebraGraded 0 0 0 rfl).hom
      (r.hom unitPoint ⊗ₜ[ℚ] r.hom unitPoint)
  exact hvalue.trans ((congrArg tmap.hom hunit).trans htensor)

private def generatorLinear : ℚ →ₗ[ℚ] grade 1 where
  toFun r := r • t
  map_add' r s := add_smul r s t
  map_smul' r s := mul_smul r s t

private def unitGeneratorCochain : HomComplex.Cochain (reconstruction.obj U) A 1 :=
  HomComplex.Cochain.mk fun p q hpq =>
    if hp : p = 0 then
      eqToHom (congrArg (fun i => (reconstruction.obj U).X i) hp) ≫
        unitCoordinate.hom ≫ ModuleCat.ofHom generatorLinear ≫
          eqToHom (congrArg A.X (show 1 = q by omega))
    else 0

private lemma unitGeneratorCochain_zero : unitGeneratorCochain.v 0 1 rfl =
    unitCoordinate.hom ≫ ModuleCat.ofHom generatorLinear := by
  simp only [unitGeneratorCochain, HomComplex.Cochain.mk_v, dif_pos rfl,
    eqToHom_refl, Category.id_comp, Category.comp_id]
  rfl

private lemma unitGeneratorCochain_other (p q : ℤ) (hpq : p + 1 = q) (hp : p ≠ 0) :
    unitGeneratorCochain.v p q hpq = 0 := by
  simp only [unitGeneratorCochain, HomComplex.Cochain.mk_v, dif_neg hp]

private def tau : HomComplex.Cochain C A 1 :=
  (HomComplex.Cochain.ofHom rightProjection).comp unitGeneratorCochain (zero_add 1)

private lemma tau_zero_one : tau.v 0 1 rfl =
    rightProjection.f 0 ≫ unitCoordinate.hom ≫ ModuleCat.ofHom generatorLinear := by
  rw [tau, HomComplex.Cochain.zero_cochain_comp_v,
    HomComplex.Cochain.ofHom_v, unitGeneratorCochain_zero]
  rfl

private lemma tau_g : (tau.v 0 1 rfl).hom g = 0 := by
  rw [tau_zero_one]
  let decode : (reconstruction.obj U).X 0 →ₗ[ℚ] ℚ := unitCoordinate.hom.hom
  change generatorLinear (decode ((rightProjection.f 0).hom g)) = 0
  have hd : decode ((rightProjection.f 0).hom g) = 0 :=
    (congrArg decode rightProjection_g).trans decode.map_zero
  exact (congrArg generatorLinear hd).trans generatorLinear.map_zero

private lemma tau_h : (tau.v 0 1 rfl).hom h = t := by
  rw [tau_zero_one]
  change generatorLinear (unitCoordinate.hom.hom ((rightProjection.f 0).hom h)) = t
  rw [rightProjection_h, unitCoordinate.inv_hom_id_apply]
  exact one_smul ℚ t

private lemma coaug_vanish :
    (HomComplex.Cochain.ofHom coaug).comp tau (zero_add 1) = 0 := by
  unfold tau
  rw [← HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    ← HomComplex.Cochain.ofHom_comp, coaug_rightProjection,
    HomComplex.Cochain.ofHom_zero, HomComplex.Cochain.zero_comp]

private lemma unitGenerator_aug_vanish :
    unitGeneratorCochain.comp (HomComplex.Cochain.ofHom aug) (add_zero 1) = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  rw [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
    HomComplex.Cochain.zero_v]
  by_cases hp : p = 0
  · subst p
    have hq : q = 1 := by omega
    subst q
    have hv : unitGeneratorCochain.v 0 1 (by omega) =
        unitCoordinate.hom ≫ ModuleCat.ofHom generatorLinear :=
      unitGeneratorCochain_zero
    have ha : aug.f 1 = 0 := aug_one_component
    change unitGeneratorCochain.v 0 1 (by omega) ≫ aug.f 1 = 0
    rw [hv, ha]
    exact CategoryTheory.Limits.comp_zero
  · rw [unitGeneratorCochain_other p q hpq hp]
    exact CategoryTheory.Limits.zero_comp

private lemma aug_vanish : tau.comp (HomComplex.Cochain.ofHom aug) (add_zero 1) = 0 := by
  unfold tau
  rw [HomComplex.Cochain.comp_assoc_of_first_is_zero_cochain,
    unitGenerator_aug_vanish, HomComplex.Cochain.comp_zero]

private lemma differential_A (i j : ℤ) : A.d i j = 0 := rfl
private lemma differential_C (i j : ℤ) : C.d i j = 0 := rfl

private lemma tau_differential : HomComplex.δ 1 (1 + 1) tau = 0 := by
  apply HomComplex.Cochain.ext
  intro p q hpq
  rw [HomComplex.δ_v 1 (1 + 1) rfl tau p q hpq (q - 1) (p + 1) rfl rfl,
    HomComplex.Cochain.zero_v]
  have hA : A.d (q - 1) q = 0 := differential_A _ _
  have hC : C.d p (p + 1) = 0 := differential_C _ _
  rw [hA, hC, CategoryTheory.Limits.comp_zero, CategoryTheory.Limits.zero_comp,
    smul_zero, zero_add]

private lemma tensor_tau_zero_two :
    ιTensorObj C C 0 0 0 rfl ≫ (HomComplex.Cochain.tensor tau tau).v 0 2 rfl =
      (tau.v 0 1 rfl ⊗ₘ tau.v 0 1 rfl) ≫ ιTensorObj A A 1 1 2 rfl := by
  rw [HomComplex.Cochain.tensor_v, ι_mapBifunctorDesc]
  simp only [mul_zero, Int.negOnePow_zero, one_smul, zero_add]
  rfl

private lemma convolution_h : ((conv tau tau).v 0 2 rfl).hom h = tSquared := by
  let tensorThenMul : C.X 0 ⊗ C.X 0 ⟶ A.X 2 :=
    (tau.v 0 1 rfl ⊗ₘ tau.v 0 1 rfl) ≫ mulMap 1 1 2 rfl
  have hs : ιTensorObj C C 0 0 0 rfl ≫ (HomComplex.Cochain.tensor tau tau).v 0 2 rfl ≫
      (MonObj.mul (X := A)).f 2 =
        tensorThenMul := by
    dsimp only [tensorThenMul]
    rw [← Category.assoc, tensor_tau_zero_two, Category.assoc, reconstructed_mul_summand]
  have hconv : ((conv tau tau).v 0 2 rfl).hom h =
      (ιTensorObj C C 0 0 0 rfl ≫ (HomComplex.Cochain.tensor tau tau).v 0 2 rfl ≫
        (MonObj.mul (X := A)).f 2).hom (h ⊗ₜ[ℚ] h) := by
    simp only [conv, HomComplex.Cochain.comp_zero_cochain_v,
      HomComplex.Cochain.zero_cochain_comp_v, HomComplex.Cochain.ofHom_v]
    change ((MonObj.mul (X := A)).f 2).hom
      (((HomComplex.Cochain.tensor tau tau).v 0 2 rfl).hom
        (((ComonObj.comul (X := C)).f 0).hom h)) = _
    rw [comul_h]
    rfl
  have hv :
      (ιTensorObj C C 0 0 0 rfl ≫ (HomComplex.Cochain.tensor tau tau).v 0 2 rfl ≫
        (MonObj.mul (X := A)).f 2).hom (h ⊗ₜ[ℚ] h) =
          tensorThenMul.hom (h ⊗ₜ[ℚ] h) :=
    LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hs) (h ⊗ₜ[ℚ] h)
  have hvalue : tensorThenMul.hom (h ⊗ₜ[ℚ] h) = (tSquared : A.X 2) := by
    change (mulMap 1 1 2 rfl).hom
      (TensorProduct.map (tau.v 0 1 rfl).hom (tau.v 0 1 rfl).hom (h ⊗ₜ[ℚ] h)) = _
    rw [TensorProduct.map_tmul, tau_h]
    apply Subtype.ext
    exact mulMap_tmul 1 1 2 rfl t t
  exact hconv.trans (hv.trans hvalue)

private lemma convolution_ne_zero : conv tau tau ≠ 0 := by
  intro hz
  have hm : (conv tau tau).v 0 2 rfl = 0 :=
    (HomComplex.Cochain.congr_v hz 0 2 rfl).trans (HomComplex.Cochain.zero_v 0 2 rfl)
  have hv : ((conv tau tau).v 0 2 rfl).hom h = 0 := by
    have hv := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hm) h
    change ((conv tau tau).v 0 2 rfl).hom h = (0 : C.X 0 →ₗ[ℚ] A.X 2) h at hv
    exact hv
  have ht : (tSquared : A.X 2) = 0 := convolution_h.symm.trans hv
  have ht' : (tSquared : grade 2) = 0 := by
    change (tSquared : grade 2) = 0 at ht
    exact ht
  exact tSquared_ne_zero ht'

private lemma maurer_cartan_fails : HomComplex.δ 1 (1 + 1) tau + conv tau tau ≠ 0 := by
  rw [tau_differential, zero_add]
  exact convolution_ne_zero

-- These points are formed in the native homogeneous pieces before any cochain convolution.
example : (t : T) = TensorAlgebra.ι ℚ (1 : ℚ) := rfl

example : tSquared ≠ 0 := tSquared_ne_zero

example : augmentation (t : T) = 0 := by
  simp only [augmentation, t, generator, TensorAlgebra.lift_ι_apply, LinearMap.zero_apply]

example (i : ℤ) (hi : i < 0) (x : algebraGraded i) : x = 0 := by
  apply Subtype.ext
  exact (Submodule.mem_bot ℚ).mp (by simpa [grade, not_le.mpr hi] using x.property)

example : g ≠ 0 ∧ h ≠ 0 ∧ g ≠ h := ⟨g_ne_zero, h_ne_zero, g_ne_h⟩

example : ((ComonObj.comul (X := C)).f 0).hom g =
    (ιTensorObj C C 0 0 0 rfl).hom (g ⊗ₜ[ℚ] g) := comul_g

example : ((ComonObj.comul (X := C)).f 0).hom h =
    (ιTensorObj C C 0 0 0 rfl).hom (h ⊗ₜ[ℚ] h) := comul_h

example : (tau.v 0 1 rfl).hom g = 0 := tau_g

example : (tau.v 0 1 rfl).hom h = t := tau_h

example : (HomComplex.Cochain.ofHom coaug).comp tau (zero_add 1) = 0 := coaug_vanish

example : tau.comp (HomComplex.Cochain.ofHom aug) (add_zero 1) = 0 := aug_vanish

example : ((conv tau tau).v 0 2 rfl).hom h = tSquared := convolution_h

example : HomComplex.δ 1 (1 + 1) tau + conv tau tau ≠ 0 := maurer_cartan_fails

example : ¬ ∃ z : TwistingCochain (R := ℚ) (C := C) (A := A), z.tau = tau := by
  rintro ⟨z, hz⟩
  have hm := z.maurer_cartan
  rw [hz] at hm
  exact maurer_cartan_fails hm

end MathlibExtTest.TwistingNormalizationMaurerCartan

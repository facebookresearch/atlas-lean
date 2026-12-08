/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.CategoryTheory.HermitianDuality.Equivalence
import MathlibExt.CategoryTheory.HermitianDuality.Kernels
import MathlibExt.CategoryTheory.HermitianDuality.Transport
import Mathlib.CategoryTheory.SingleObj
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.NormNum

/-!
# Consumers of categorical Hermitian objects

The generic examples keep independent object and morphism universes and use
only a natural bidual map. The single-object category with endomorphism monoid
`ℕ` supplies a degenerate test: the bidual map and Hermitian form are zero,
specified adjoints need not be unique, and the ambient category has no zero
object. Kernel and cokernel constructions still apply to the zero pair and
retain arbitrary, distinct forward and adjoint components in their lifts. A second fixture
uses two-by-two rational matrices and the symmetric form `diag(1, 2)` to compute adjoints
of noncommuting shears and the nonzero transported form.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.HermitianDuality
  CategoryTheory.HermitianDuality.HermitianObject Opposite

universe v u

namespace HermitianDualityTests

section Generic

variable {C : Type u} [Category.{v} C]
  (D : Cᵒᵖ ⥤ C) (δ : 𝟭 C ⟶ D.rightOp ⋙ D)
  {X Y Z : HermitianObject D δ}

-- Identities and compositions retain both maps under independent hom/object universes.
example {f g : X ⟶ Y} (h₁ : f.hom = g.hom) (h₂ : f.adjoint = g.adjoint) : f = g :=
  Hom.ext h₁ h₂

-- Categorical morphism notation must be registered with the extensionality tactic too.
example {f g : X ⟶ Y} (h₁ : f.hom = g.hom) (h₂ : f.adjoint = g.adjoint) : f = g := by
  ext <;> assumption

example : (Hom.id X).hom = 𝟙 X.obj := rfl

example : (Hom.id X).adjoint = 𝟙 X.obj := rfl

example (f : X ⟶ Y) (g : Y ⟶ Z) : (Hom.comp f g).hom = f.hom ≫ g.hom := rfl

example (f : X ⟶ Y) (g : Y ⟶ Z) :
    (Hom.comp f g).adjoint = g.adjoint ≫ f.adjoint := rfl

example : (𝟙 X : X ⟶ X).hom = 𝟙 X.obj := Hom.id_hom X

example : (𝟙 X : X ⟶ X).adjoint = 𝟙 X.obj := Hom.id_adjoint X

example (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).hom = f.hom ≫ g.hom :=
  Hom.comp_hom f g

example (f : X ⟶ Y) (g : Y ⟶ Z) : (f ≫ g).adjoint = g.adjoint ≫ f.adjoint :=
  Hom.comp_adjoint f g

example (f : X ⟶ Y) : f.dagger.hom = f.adjoint := Hom.dagger_hom f

example (f : X ⟶ Y) : f.dagger.adjoint = f.hom := Hom.dagger_adjoint f

example (f : X ⟶ Y) : f.dagger.dagger = f := Hom.dagger_dagger f

example : (𝟙 X : X ⟶ X).dagger = 𝟙 X := Hom.dagger_id X

example (f : X ⟶ Y) : f.hom ≫ Y.form = X.form ≫ D.map f.adjoint.op :=
  f.reverse_relation

example [Mono X.form] (f : X.obj ⟶ Y.obj) (a b : Y.obj ⟶ X.obj)
    (ha : a ≫ X.form = Y.form ≫ D.map f.op)
    (hb : b ≫ X.form = Y.form ≫ D.map f.op) : a = b :=
  Hom.adjoint_unique f a b ha hb

-- Both functors simplify to the specified dagger and its right opposite.
example : (daggerEquivalence D δ).functor = daggerFunctor D δ := by simp

example : (daggerEquivalence D δ).inverse = (daggerFunctor D δ).rightOp := by simp

example (f : X ⟶ Y) : (daggerEquivalence D δ).functor.map f.op = f.dagger := rfl

example (f : X ⟶ Y) : (daggerEquivalence D δ).inverse.map f = f.dagger.op := rfl

example (X : HermitianObject D δ) :
    (daggerEquivalence D δ).unitIso.hom.app (op X) = 𝟙 (op X) := by
  simp only [daggerEquivalence_unitIso_hom_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerEquivalence D δ).counitIso.hom.app X = 𝟙 X := by
  simp only [daggerEquivalence_counitIso_hom_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerEquivalence D δ).unitIso.inv.app (op X) = 𝟙 (op X) := by
  simp only [daggerEquivalence_unitIso_inv_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerEquivalence D δ).counitIso.inv.app X = 𝟙 X := by
  simp only [daggerEquivalence_counitIso_inv_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerBidualIso D δ).hom.app X = 𝟙 X := by
  simp only [daggerBidualIso_hom_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerBidualIso D δ).inv.app X = 𝟙 X := by
  simp only [daggerBidualIso_inv_app]
  rfl

example (X : HermitianObject D δ) :
    (daggerFunctor D δ).map ((daggerBidualIso D δ).inv.app X).op ≫
        (daggerBidualIso D δ).inv.app ((daggerFunctor D δ).obj (op X)) =
      𝟙 ((daggerFunctor D δ).obj (op X)) :=
  isInvolutiveDual_daggerFunctor D δ X

example (f : X ⟶ Y) (g : Y ⟶ Z) :
    (daggerEquivalence D δ).functor.map (f ≫ g).op = g.dagger ≫ f.dagger := by
  exact Hom.dagger_comp f g

-- Monicity suffices for the faithful-map calculation; invertible forms are not assumed.
example [Mono X.form] {f g : X ⟶ Y}
    (h : (forget D δ).map f = (forget D δ).map g) : f = g :=
  Hom.ext_of_hom h

-- The original ambient maps, including the inverse maps, survive form transport.
example {A B : C} (e : A ≅ X.obj) (e' : B ≅ Y.obj) (f : X ⟶ Y) :
    ((inducedIso X e).hom ≫ f ≫ (inducedIso Y e').inv).hom =
      e.hom ≫ f.hom ≫ e'.inv := rfl

example {A B : C} (e : A ≅ X.obj) (e' : B ≅ Y.obj) (f : X ⟶ Y) :
    ((inducedIso X e).hom ≫ f ≫ (inducedIso Y e').inv).adjoint =
      e'.hom ≫ f.adjoint ≫ e.inv := by
  change (e'.hom ≫ f.adjoint) ≫ e.inv = e'.hom ≫ f.adjoint ≫ e.inv
  exact Category.assoc _ _ _

example {A B : C} (e : A ≅ X.obj) (e' : B ≅ Y.obj) (f : X ⟶ Y) :
    (inducedIso X e).inv ≫ ((inducedIso X e).hom ≫ f ≫ (inducedIso Y e').inv) =
      f ≫ (inducedIso Y e').inv := by
  simp

example {A B : C} (e : A ≅ X.obj) (e' : B ≅ Y.obj) (f : X ⟶ Y) :
    (((inducedIso X e).hom ≫ f ≫ (inducedIso Y e').inv).dagger).hom =
      e'.hom ≫ f.adjoint ≫ e.inv := by
  change (e'.hom ≫ f.adjoint) ≫ e.inv = e'.hom ≫ f.adjoint ≫ e.inv
  exact Category.assoc _ _ _

example {A B : C} (Y : HermitianObject D δ) (f : A ⟶ Y.obj) (g : B ⟶ A) :
    induced (induced Y f) g = induced Y (g ≫ f) := induced_comp Y f g

example (Y : HermitianObject D δ) : induced Y (𝟙 Y.obj) = Y := induced_id Y

-- Induced forms are the displayed composite, without monicity or invertibility of `f`.
example {A : C} (Y : HermitianObject D δ) (f : A ⟶ Y.obj) :
    (induced Y f).form = f ≫ Y.form ≫ D.map f.op := rfl

example {A : C} (e : A ≅ X.obj) : (inducedIso X e).hom.hom = e.hom := rfl

example {A : C} (e : A ≅ X.obj) : (inducedIso X e).hom.adjoint = e.inv := rfl

example {A : C} (e : A ≅ X.obj) : (inducedIso X e).inv.hom = e.inv := rfl

example {A : C} (e : A ≅ X.obj) : (inducedIso X e).inv.adjoint = e.hom := rfl

-- The forgetful functor keeps only forward maps.
example (f : X ⟶ Y) : (forget D δ).map f = f.hom := rfl

example (f : X ⟶ Y) : (daggerFunctor D δ).map f.op = f.dagger := rfl

end Generic

namespace Degenerate

private abbrev C := SingleObj ℕ

private instance : HasZeroMorphisms C where
  zero _ _ := ⟨(0 : ℕ)⟩
  comp_zero f _ := Nat.zero_mul f
  zero_comp _ {_Y _Z} f := Nat.mul_zero f

private def D : Cᵒᵖ ⥤ C where
  obj X := X.unop
  map f := f.unop
  map_id _ := rfl
  map_comp _ _ := Nat.mul_comm _ _

private instance : D.PreservesZeroMorphisms where
  map_zero _ _ := rfl

private def δ : 𝟭 C ⟶ D.rightOp ⋙ D := 0

private def H : HermitianObject D δ where
  obj := SingleObj.star ℕ
  form := 0
  symmetric := by simp [δ]

private def pair (f a : ℕ) : H ⟶ H where
  hom := f
  adjoint := a
  relation := by simp [H]

-- The natural bidual map in this model is not invertible.
example : ¬IsIso (δ.app (SingleObj.star ℕ)) := by
  intro h
  let : IsIso (δ.app (SingleObj.star ℕ)) := h
  have hId : (𝟙 (SingleObj.star ℕ) : SingleObj.star ℕ ⟶ SingleObj.star ℕ) = 0 :=
    (IsIso.hom_inv_id (δ.app (SingleObj.star ℕ))).symm.trans zero_comp
  exact Nat.one_ne_zero hId

-- The two maps of a pair remain independently observable when the form is zero.
example : pair 1 0 ≠ pair 1 1 := by
  intro h
  exact Nat.zero_ne_one (congrArg Hom.adjoint h)

example : ¬(forget D δ).Faithful := by
  intro h
  let : (forget D δ).Faithful := h
  have he : pair 1 0 = pair 1 1 := (forget D δ).map_injective rfl
  exact Nat.zero_ne_one (congrArg Hom.adjoint he)

-- Zero objects are unavailable in the ambient category.
example : ¬HasZeroObject C := by
  intro h
  obtain ⟨X, hX⟩ := h.zero
  have h01 : (0 : X ⟶ X) = 𝟙 X := hX.eq_of_src _ _
  exact Nat.zero_ne_one h01

private theorem w : (𝟙 H : H ⟶ H) ≫ (0 : H ⟶ H) = 0 := comp_zero

private def hi :
    IsLimit (KernelFork.ofι (𝟙 H : H ⟶ H).hom
      ((Hom.comp_eq_zero_iff (𝟙 H) 0).mp w).1) :=
  KernelFork.IsLimit.ofId 0 rfl

private def hr :
    IsColimit (CokernelCofork.ofπ (𝟙 H : H ⟶ H).adjoint
      ((Hom.comp_eq_zero_iff (𝟙 H) 0).mp w).2) :=
  CokernelCofork.IsColimit.ofId 0 rfl

-- A genuine limiting fork is constructed, although δ and all forms are degenerate.
private def kernelWitness : IsLimit (KernelFork.ofι (𝟙 H) w) :=
  Hom.kernelForkIsLimit (𝟙 H) 0 w hi hr

example : (kernelWitness.lift (KernelFork.ofι (pair 2 7) comp_zero)).hom = (2 : ℕ) := by
  have h := kernelWitness.fac (KernelFork.ofι (pair 2 7) comp_zero)
    WalkingParallelPair.zero
  simpa [pair] using congrArg Hom.hom h

example : (kernelWitness.lift (KernelFork.ofι (pair 2 7) comp_zero)).adjoint = (7 : ℕ) := by
  have h := kernelWitness.fac (KernelFork.ofι (pair 2 7) comp_zero)
    WalkingParallelPair.zero
  simpa [pair] using congrArg Hom.adjoint h

private theorem wp : (0 : H ⟶ H) ≫ 𝟙 H = 0 := zero_comp

private def hp :
    IsColimit (CokernelCofork.ofπ (𝟙 H : H ⟶ H).hom
      ((Hom.comp_eq_zero_iff 0 (𝟙 H)).mp wp).1) :=
  CokernelCofork.IsColimit.ofId 0 rfl

private def hj :
    IsLimit (KernelFork.ofι (𝟙 H : H ⟶ H).adjoint
      ((Hom.comp_eq_zero_iff 0 (𝟙 H)).mp wp).2) :=
  KernelFork.IsLimit.ofId 0 rfl

private def cokernelWitness : IsColimit (CokernelCofork.ofπ (𝟙 H) wp) :=
  Hom.cokernelCoforkIsColimit 0 (𝟙 H) wp hp hj

example : (cokernelWitness.desc (CokernelCofork.ofπ (pair 2 7) zero_comp)).hom = (2 : ℕ) := by
  have h := cokernelWitness.fac (CokernelCofork.ofπ (pair 2 7) zero_comp)
    WalkingParallelPair.one
  simpa [pair] using congrArg Hom.hom h

example : (cokernelWitness.desc (CokernelCofork.ofπ (pair 2 7) zero_comp)).adjoint = (7 : ℕ) := by
  have h := cokernelWitness.fac (CokernelCofork.ofπ (pair 2 7) zero_comp)
    WalkingParallelPair.one
  simpa [pair] using congrArg Hom.adjoint h

-- The explicit lift and descender components are the supplied ambient universal maps.
example :
    (Hom.kernelLift (𝟙 H) 0 w hi hr (pair 2 7) comp_zero).hom =
      hi.lift (KernelFork.ofι (pair 2 7).hom
        ((Hom.comp_eq_zero_iff (pair 2 7) 0).mp comp_zero).1) :=
  Hom.kernelLift_hom (𝟙 H) 0 w hi hr (pair 2 7) comp_zero

example :
    (Hom.kernelLift (𝟙 H) 0 w hi hr (pair 2 7) comp_zero).adjoint =
      hr.desc (CokernelCofork.ofπ (pair 2 7).adjoint
        ((Hom.comp_eq_zero_iff (pair 2 7) 0).mp comp_zero).2) :=
  Hom.kernelLift_adjoint (𝟙 H) 0 w hi hr (pair 2 7) comp_zero

example : Hom.kernelLift (𝟙 H) 0 w hi hr (pair 2 7) comp_zero ≫ 𝟙 H = pair 2 7 :=
  Hom.kernelLift_comp (𝟙 H) 0 w hi hr (pair 2 7) comp_zero

-- Uniqueness singles out the actual pair `(2, 7)` rather than any pair with forward map `2`.
example : pair 2 7 = Hom.kernelLift (𝟙 H) 0 w hi hr (pair 2 7) comp_zero :=
  Hom.eq_kernelLift (𝟙 H) 0 w hi hr (pair 2 7) comp_zero (pair 2 7) (Category.comp_id _)

example :
    (Hom.cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp).hom =
      hp.desc (CokernelCofork.ofπ (pair 2 7).hom
        ((Hom.comp_eq_zero_iff 0 (pair 2 7)).mp zero_comp).1) :=
  Hom.cokernelDesc_hom 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp

example :
    (Hom.cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp).adjoint =
      hj.lift (KernelFork.ofι (pair 2 7).adjoint
        ((Hom.comp_eq_zero_iff 0 (pair 2 7)).mp zero_comp).2) :=
  Hom.cokernelDesc_adjoint 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp

example : 𝟙 H ≫ Hom.cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp = pair 2 7 :=
  Hom.comp_cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp

example : pair 2 7 = Hom.cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp :=
  Hom.eq_cokernelDesc 0 (𝟙 H) wp hp hj (pair 2 7) zero_comp (pair 2 7) (Category.id_comp _)

-- Zero pairs have both components zero and are exchanged by the dagger.
example : (0 : H ⟶ H).hom = 0 := Hom.zero_hom H H

example : (0 : H ⟶ H).adjoint = 0 := Hom.zero_adjoint H H

example : (0 : H ⟶ H).dagger = 0 := Hom.dagger_zero H H

example : (daggerFunctor D δ).map (0 : H ⟶ H).op = 0 := Functor.map_zero _ _ _

example : (forget D δ).map (0 : H ⟶ H) = 0 := Functor.map_zero _ _ _

-- A composite vanishes only when both component composites vanish.
example : ¬(pair 1 0 ≫ pair 1 1 = 0) := by
  intro h
  have h' := ((Hom.comp_eq_zero_iff (pair 1 0) (pair 1 1)).mp h).1
  exact Nat.one_ne_zero h'

example : pair 0 1 ≫ pair 1 0 = 0 :=
  (Hom.comp_eq_zero_iff (pair 0 1) (pair 1 0)).mpr ⟨Nat.mul_zero 1, Nat.zero_mul 1⟩

end Degenerate

namespace NonzeroForm

-- Matrices use Mathlib's single-object category, so composition is reversed multiplication.
private abbrev Mat := Matrix (Fin 2) (Fin 2) ℚ
private abbrev MatrixCategory := SingleObj Mat

private def dual : MatrixCategoryᵒᵖ ⥤ MatrixCategory where
  obj X := X.unop
  map f := (f.unop : Mat).transpose
  map_id X := by
    change (1 : Mat).transpose = 1
    exact Matrix.transpose_one
  map_comp f g := Matrix.transpose_mul (f.unop : Mat) (g.unop : Mat)

private def bidual : 𝟭 MatrixCategory ⟶ dual.rightOp ⋙ dual where
  app X := (1 : Mat)
  naturality X Y f := by
    change (1 : Mat) * (f : Mat) = (f : Mat).transpose.transpose * 1
    simp

private def weighted : HermitianObject dual bidual where
  obj := SingleObj.star Mat
  form := !![1, 0; 0, 2]
  symmetric := by
    change (!![1, 0; 0, 2] : Mat).transpose * 1 = !![1, 0; 0, 2]
    rw [mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl

private def upper : weighted ⟶ weighted where
  hom := !![1, 1; 0, 1]
  adjoint := !![1, 0; 1 / 2, 1]
  relation := by
    change ((!![1, 0; 0, 2] : Mat) * !![1, 0; 1 / 2, 1] : Mat) =
      ((!![1, 1; 0, 1] : Mat).transpose * !![1, 0; 0, 2] : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

private def lower : weighted ⟶ weighted where
  hom := !![1, 0; 1, 1]
  adjoint := !![1, 2; 0, 1]
  relation := by
    change ((!![1, 0; 0, 2] : Mat) * !![1, 2; 0, 1] : Mat) =
      ((!![1, 0; 1, 1] : Mat).transpose * !![1, 0; 0, 2] : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- The symmetric form is nonzero and is not the identity form.
example : weighted.form ≠ (0 : Mat) := by
  intro equality
  have h := congrArg (fun matrix : Mat ↦ matrix 0 0) equality
  change (1 : ℚ) = 0 at h
  exact one_ne_zero h

example : weighted.form ≠ (1 : Mat) := by
  intro equality
  have h := congrArg (fun matrix : Mat ↦ matrix 1 1) equality
  change (2 : ℚ) = 1 at h
  norm_num at h

-- For this nonidentity shear, the specified adjoint is genuinely different from the map.
example : upper.adjoint ≠ upper.hom := by
  intro equality
  have h := congrArg (fun matrix : Mat ↦ matrix 1 0) equality
  change (1 / 2 : ℚ) = 0 at h
  norm_num at h

-- Both sides of the derived reverse relation equal the nonsymmetric matrix `H S = Aᵀ H`.
example : upper.hom ≫ weighted.form = (!![1, 1; 0, 2] : Mat) := by
  change ((!![1, 0; 0, 2] : Mat) * !![1, 1; 0, 1] : Mat) = (!![1, 1; 0, 2] : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : weighted.form ≫ dual.map upper.adjoint.op = (!![1, 1; 0, 2] : Mat) := by
  change ((!![1, 0; 1 / 2, 1] : Mat).transpose * !![1, 0; 0, 2] : Mat) =
    (!![1, 1; 0, 2] : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : upper.hom ≫ weighted.form = weighted.form ≫ dual.map upper.adjoint.op :=
  upper.reverse_relation

-- Noncommuting shears discriminate both composition orders and the adjoint order.
example : (upper ≫ lower).hom = (!![1, 1; 1, 2] : Mat) := by
  change (!![1, 0; 1, 1] : Mat) * !![1, 1; 0, 1] = !![1, 1; 1, 2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (upper ≫ lower).adjoint = (!![1, 2; 1 / 2, 2] : Mat) := by
  change (!![1, 0; 1 / 2, 1] : Mat) * !![1, 2; 0, 1] = !![1, 2; 1 / 2, 2]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (upper ≫ lower).hom ≠ (lower ≫ upper).hom := by
  intro equality
  have h := congrArg (fun matrix : Mat ↦ matrix 0 0) equality
  change ((!![1, 0; 1, 1] : Mat) * !![1, 1; 0, 1] : Mat) 0 0 =
    ((!![1, 1; 0, 1] : Mat) * !![1, 0; 1, 1] : Mat) 0 0 at h
  norm_num [Matrix.mul_apply, Fin.sum_univ_two] at h

private def shearIso : weighted.obj ≅ weighted.obj where
  hom := upper.hom
  inv := !![1, -1; 0, 1]
  hom_inv_id := by
    change (!![1, -1; 0, 1] : Mat) * !![1, 1; 0, 1] = (1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]
  inv_hom_id := by
    change (!![1, 1; 0, 1] : Mat) * !![1, -1; 0, 1] = (1 : Mat)
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

-- Transport computes the nonzero, nondiagonal form Sᵀ H S, not H or S H Sᵀ.
example : (induced weighted shearIso.hom).form = (!![1, 1; 1, 3] : Mat) := by
  change ((!![1, 1; 0, 1] : Mat).transpose * !![1, 0; 0, 2]) *
    !![1, 1; 0, 1] = (!![1, 1; 1, 3] : Mat)
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]

example : (inducedIso weighted shearIso).inv.hom = (!![1, -1; 0, 1] : Mat) := rfl

example : (inducedIso weighted shearIso).hom.adjoint = (!![1, -1; 0, 1] : Mat) := rfl

end NonzeroForm

end HermitianDualityTests

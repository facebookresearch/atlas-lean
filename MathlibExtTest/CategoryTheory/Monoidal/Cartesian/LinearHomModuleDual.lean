/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.LinearHomModuleDual
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Data.Rat.Defs
public import Mathlib.Tactic.NormNum

/-!
Consumers for module-valued internal duals. The first section assumes only the three closed
objects and the defining equalizer for one module over a commutative internal ring. The functorial
section assumes Cartesian closed structure and equalizers. The type examples use an arbitrary
commutative ring and distinguish the zero functional from right multiplication.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace LinearHomModuleDualTest

section FixedModule

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] (M : ModuleObjCat R)
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M (ModuleObjCat.regular R))
    (ModuleObjCat.lawRhs M (ModuleObjCat.regular R))]

example : (ModuleObjCat.dualModule R M).X = ModuleObjCat.dual R M :=
  ModuleObjCat.dualModule_X R M

example {T : C} (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x
      (0 : T ⟶ (ModuleObjCat.dualModule R M).X) = 0 :=
  ModuleObjCat.evaluationPoints_dualModule_zero x

example {T : C} (φ ψ : T ⟶ (ModuleObjCat.dualModule R M).X) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x (φ - ψ) =
      ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x φ -
        ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x ψ := by
  rw [sub_eq_add_neg, ModuleObjCat.evaluationPoints_dualModule_add,
    ModuleObjCat.evaluationPoints_dualModule_neg, sub_eq_add_neg]

example {T : C} (c : T ⟶ R) (φ : T ⟶ (ModuleObjCat.dualModule R M).X) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x (c • φ) =
      c * (show T ⟶ R from ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x φ) :=
  ModuleObjCat.evaluationPoints_dualModule_smul c φ x

/-- The dual-module operations are distributive at the level of values. -/
example {T : C} (c d : T ⟶ R) (φ : T ⟶ (ModuleObjCat.dualModule R M).X) (x : T ⟶ M.X) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x (c • φ + d • φ) =
      (c + d) * (show T ⟶ R from ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x φ) := by
  rw [ModuleObjCat.evaluationPoints_dualModule_add, ModuleObjCat.evaluationPoints_dualModule_smul,
    ModuleObjCat.evaluationPoints_dualModule_smul]
  exact (add_mul c d _).symm

end FixedModule

section Functorial

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  [MonoidalClosed C] [HasEqualizers C] {R : C} [CommRingObj R] {M N : ModuleObjCat R}

example (P : (ModuleObjCat R)ᵒᵖ) :
    (ModuleObjCat.dualModuleFunctor R).obj P = ModuleObjCat.dualModule R P.unop :=
  ModuleObjCat.dualModuleFunctor_obj R P

example (f : M ⟶ N) :
    ((ModuleObjCat.dualModuleFunctor R).map f.op).hom =
      ModuleObjCat.precomp f (ModuleObjCat.regular R) :=
  ModuleObjCat.dualModuleFunctor_map_hom R f.op

example : (ModuleObjCat.dualModuleFunctor R).Additive :=
  ModuleObjCat.dualModuleFunctor_additive R

example (f g : M ⟶ N) :
    (ModuleObjCat.dualModuleFunctor R).map (f.op + g.op) =
      (ModuleObjCat.dualModuleFunctor R).map f.op + (ModuleObjCat.dualModuleFunctor R).map g.op :=
  Functor.map_add _

example (P : (ModuleObjCat R)ᵒᵖ) :
    (ModuleObjCat.dualModuleFunctorForgetIso R).hom.app P = 𝟙 _ :=
  ModuleObjCat.dualModuleFunctorForgetIso_hom_app R P

example (P : (ModuleObjCat R)ᵒᵖ) :
    (ModuleObjCat.dualModuleFunctorForgetIso R).inv.app P = 𝟙 _ :=
  ModuleObjCat.dualModuleFunctorForgetIso_inv_app R P

example (e : M ≅ N) :
    (ModuleObjCat.forget R).mapIso (ModuleObjCat.dualModuleIso e) = ModuleObjCat.dualIso e :=
  ModuleObjCat.forget_mapIso_dualModuleIso e

example (e : M ≅ N) :
    (ModuleObjCat.dualModuleIso e).hom.hom = ModuleObjCat.precomp e.hom (ModuleObjCat.regular R) :=
  rfl

example (e : M ≅ N) :
    (ModuleObjCat.dualModuleIso e).inv.hom = ModuleObjCat.precomp e.inv (ModuleObjCat.regular R) :=
  rfl

example (f : M ⟶ N) {A : C} (v : A ⟶ M.X) (d : A ⟶ ModuleObjCat.dual R N) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) v
        (d ≫ ((ModuleObjCat.dualModuleFunctor R).map f.op).hom) =
      ModuleObjCat.evaluationPoints N (ModuleObjCat.regular R) (v ≫ f.hom) d :=
  ModuleObjCat.evaluationPoints_dualModuleFunctor_map f v d

/-- The dual of a sum of maps evaluates to the sum of the two pulled-back values. -/
example (f g : M ⟶ N) {A : C} (v : A ⟶ M.X) (d : A ⟶ ModuleObjCat.dual R N) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) v
        (d ≫ ((ModuleObjCat.dualModuleFunctor R).map (f + g).op).hom) =
      ModuleObjCat.evaluationPoints N (ModuleObjCat.regular R) (v ≫ f.hom) d +
        ModuleObjCat.evaluationPoints N (ModuleObjCat.regular R) (v ≫ g.hom) d := by
  change ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) v
      (d ≫ (ModuleObjCat.linearHomModulePrecomp (f + g) (ModuleObjCat.regular R)).hom) = _
  rw [ModuleObjCat.evaluationPoints_dualModuleFunctor_map, ModuleObjCat.hom_add,
    AddMonObj.comp_add, ModuleObjCat.evaluationPoints_add]

end Functorial

section FixedDualMaps

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] {M N : ModuleObjCat R}
  [Closed M.X] [Closed (M.X ⊗ M.X)] [Closed (R ⊗ M.X)]
  [Closed N.X] [Closed (N.X ⊗ N.X)] [Closed (R ⊗ N.X)]
  [HasEqualizer (ModuleObjCat.lawLhs M (ModuleObjCat.regular R))
    (ModuleObjCat.lawRhs M (ModuleObjCat.regular R))]
  [HasEqualizer (ModuleObjCat.lawLhs N (ModuleObjCat.regular R))
    (ModuleObjCat.lawRhs N (ModuleObjCat.regular R))]

example (e : M ≅ N) :
    (ModuleObjCat.dualModuleIso e).inv.hom = ModuleObjCat.precomp e.inv (ModuleObjCat.regular R) :=
  rfl

example (e : M ≅ N) :
    (ModuleObjCat.forget R).mapIso (ModuleObjCat.dualModuleIso e) = ModuleObjCat.dualIso e :=
  ModuleObjCat.forget_mapIso_dualModuleIso e

example (f : M ⟶ N) {A : C} (x : A ⟶ M.X) (φ : A ⟶ ModuleObjCat.dual R N) :
    ModuleObjCat.evaluationPoints M (ModuleObjCat.regular R) x
        (φ ≫ (ModuleObjCat.linearHomModulePrecomp f (ModuleObjCat.regular R)).hom) =
      ModuleObjCat.evaluationPoints N (ModuleObjCat.regular R) (x ≫ f.hom) φ :=
  ModuleObjCat.evaluationPoints_dualModuleFunctor_map f x φ

end FixedDualMaps

noncomputable section Types

@[instance_reducible]
private def typeCommRingObj (S : Type u) [CommRing S] : CommRingObj (C := Type u) S where
  zero := ↾fun _ ↦ 0
  add := ↾fun p ↦ p.1 + p.2
  neg := ↾fun x ↦ -x
  one := ↾fun _ ↦ 1
  mul := ↾fun p ↦ p.1 * p.2
  zero_add := by ext p; exact _root_.zero_add p.2
  add_zero := by ext p; exact _root_.add_zero p.1
  add_assoc := by ext p; exact _root_.add_assoc p.1.1 p.1.2 p.2
  left_neg := by ext x; exact neg_add_cancel x
  right_neg := by ext x; exact add_neg_cancel x
  add_comm := by ext p; exact _root_.add_comm p.2 p.1
  one_mul := by ext p; exact _root_.one_mul p.2
  mul_one := by ext p; exact _root_.mul_one p.1
  mul_assoc := by ext p; exact _root_.mul_assoc p.1.1 p.1.2 p.2
  mul_add := by ext p; exact _root_.mul_add p.1 p.2.1 p.2.2
  add_mul := by ext p; exact _root_.add_mul p.1.1 p.1.2 p.2
  mul_comm := by ext p; exact _root_.mul_comm p.2 p.1

local instance (S : Type u) [CommRing S] : CommRingObj (C := Type u) S := typeCommRingObj S

open ModuleObjCat

private def rightMultiplyFamily (S : Type u) [CommRing S] :
    LinearMapFamily S (regular S) (regular S) :=
  LinearMapFamily.ofEvaluation S (regular S) (regular S)
    (show S ⊗ S ⟶ S from ↾fun p : S × S ↦ p.1 * p.2)
    (by
      ext p
      change (S × S) × S at p
      change (p.1.1 + p.1.2) * p.2 = p.1.1 * p.2 + p.1.2 * p.2
      exact _root_.add_mul _ _ _)
    (by
      ext p
      change (S × S) × S at p
      change (p.1.1 * p.1.2) * p.2 = p.1.1 * (p.1.2 * p.2)
      exact _root_.mul_assoc _ _ _)

private def rightMultiplyClassifier (S : Type u) [CommRing S] : S ⟶ (dualModule S (regular S)).X :=
  (homLinearMapFamilyEquiv S (regular S) (regular S)).symm (rightMultiplyFamily S)

private theorem rightMultiply_evaluation (S : Type u) [CommRing S] (x a : S) :
    ModuleObjCat.evaluation (regular S) (regular S) (x, rightMultiplyClassifier S a) = x * a := by
  have hc := homLinearMapFamilyEquiv_symm_evaluation S (regular S) (regular S)
    (rightMultiplyFamily S)
  change ((regular S).X ◁ rightMultiplyClassifier S) ≫
      ModuleObjCat.evaluation (regular S) (regular S) =
    MonoidalClosed.uncurry (MonoidalClosed.curry
      (show S ⊗ S ⟶ S from ↾fun p : S × S ↦ p.1 * p.2)) at hc
  rw [MonoidalClosed.uncurry_curry] at hc
  have h := congrArg (fun f : (regular S).X ⊗ S ⟶ (regular S).X ↦ f (x, a)) hc
  change ModuleObjCat.evaluation (regular S) (regular S)
    (x, rightMultiplyClassifier S a) = x * a at h
  exact h

/-- Over a nontrivial commutative ring, the zero element of the dual module is not the
right-multiplication functional: evaluation at `1` distinguishes them. -/
example (S : Type u) [CommRing S] [Nontrivial S] :
    (0 : S ⟶ (dualModule S (regular S)).X) ≠ rightMultiplyClassifier S := by
  intro h
  let one : S ⟶ (regular S).X := ↾fun _ ↦ (1 : S)
  have he := congrArg (fun d ↦ evaluationPoints (regular S) (regular S) one d) h
  simp only [evaluationPoints_dualModule_zero] at he
  have h1 := congrArg (fun k : S ⟶ (regular S).X ↦ k (1 : S)) he
  change (0 : S) = ModuleObjCat.evaluation (regular S) (regular S)
    ((1 : S), rightMultiplyClassifier S 1) at h1
  rw [rightMultiply_evaluation, _root_.one_mul] at h1
  exact zero_ne_one h1

/-- The pointwise action multiplies the right-multiplication value by the scalar. -/
example (S : Type u) [CommRing S] (c : S ⟶ S) (x : S ⟶ (regular S).X) (t : S) :
    (show S from evaluationPoints (regular S) (regular S) x (c • rightMultiplyClassifier S) t) =
      (show S from c t) * ((show S from x t) * t) := by
  rw [evaluationPoints_dualModule_smul]
  have h : (show S from ModuleObjCat.evaluation (regular S) (regular S)
      (x t, rightMultiplyClassifier S t)) = (show S from x t) * t :=
    rightMultiply_evaluation S (x t) t
  exact congrArg (fun y : S ↦ (show S from c t) * y) h

private def doubleCarrierIso : (Rat : Type) ≅ Rat where
  hom := ↾fun x ↦ 2 * x
  inv := ↾fun x ↦ (1 / 2 : Rat) * x
  hom_inv_id := by
    ext x
    change (1 / 2 : Rat) * (2 * x) = x
    rw [← mul_assoc]
    norm_num
  inv_hom_id := by
    ext x
    change (2 : Rat) * ((1 / 2 : Rat) * x) = x
    rw [← mul_assoc]
    norm_num

private def doubleMap : regular (Rat : Type) ⟶ regular (Rat : Type) :=
  Hom.ofPointLaws (show Rat ⟶ Rat from ↾fun x ↦ 2 * x)
    (fun x y ↦ by
      ext t
      change (2 : Rat) * ((show Rat from x t) + (show Rat from y t)) =
        2 * (show Rat from x t) + 2 * (show Rat from y t)
      exact _root_.mul_add _ _ _)
    (fun c x ↦ by
      ext t
      change (2 : Rat) * ((show Rat from c t) * (show Rat from x t)) =
        (show Rat from c t) * (2 * (show Rat from x t))
      rw [← mul_assoc, mul_comm (2 : Rat) (show Rat from c t), mul_assoc])

private def doubleModuleIso : regular (Rat : Type) ≅ regular (Rat : Type) :=
  isoOfCarrier (M := regular (Rat : Type)) (N := regular (Rat : Type)) doubleCarrierIso
    (linear := doubleMap.isModuleObjHom)

/-- The inverse dual of multiplication by `2` pulls a functional back by multiplication by `1/2`.
At vector `2` and the functional `x ↦ 3*x`, it gives `3`, not the forward value `12`. -/
example :
    (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((2 : Rat), (show dual Rat (regular (Rat : Type)) ⟶ dual Rat (regular (Rat : Type)) from
        (dualModuleIso doubleModuleIso).inv.hom) (rightMultiplyClassifier Rat 3))) = 3 := by
  have hc := evaluationPoints_precomp doubleModuleIso.inv (regular (Rat : Type))
    (show Rat ⟶ (regular (Rat : Type)).X from ↾fun _ ↦ (2 : Rat)) (rightMultiplyClassifier Rat)
  have hv := types_congr_hom hc (3 : Rat)
  change ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((2 : Rat), precomp doubleModuleIso.inv (regular (Rat : Type))
        (rightMultiplyClassifier Rat 3)) =
    ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((1 / 2 : Rat) * 2, rightMultiplyClassifier Rat 3) at hv
  have hvRat :
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((2 : Rat), precomp doubleModuleIso.inv (regular (Rat : Type))
          (rightMultiplyClassifier Rat 3))) =
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((1 / 2 : Rat) * 2, rightMultiplyClassifier Rat 3)) := hv
  have hvalue :
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((1 / 2 : Rat) * 2, rightMultiplyClassifier Rat 3)) = ((1 / 2 : Rat) * 2) * 3 :=
    rightMultiply_evaluation Rat _ _
  exact hvRat.trans (hvalue.trans (by norm_num))

/-- The forward dual has value `12` on the same vector and functional used above. -/
example :
    (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((2 : Rat), (show dual Rat (regular (Rat : Type)) ⟶ dual Rat (regular (Rat : Type)) from
        (dualModuleIso doubleModuleIso).hom.hom) (rightMultiplyClassifier Rat 3))) = 12 := by
  have hc := evaluationPoints_precomp doubleModuleIso.hom (regular (Rat : Type))
    (show Rat ⟶ (regular (Rat : Type)).X from ↾fun _ ↦ (2 : Rat)) (rightMultiplyClassifier Rat)
  have hv := types_congr_hom hc (3 : Rat)
  change ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((2 : Rat), precomp doubleModuleIso.hom (regular (Rat : Type))
        (rightMultiplyClassifier Rat 3)) =
    ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
      ((2 : Rat) * 2, rightMultiplyClassifier Rat 3) at hv
  have hvRat :
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((2 : Rat), precomp doubleModuleIso.hom (regular (Rat : Type))
          (rightMultiplyClassifier Rat 3))) =
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((2 : Rat) * 2, rightMultiplyClassifier Rat 3)) := hv
  have hvalue :
      (show Rat from ModuleObjCat.evaluation (regular (Rat : Type)) (regular (Rat : Type))
        ((2 : Rat) * 2, rightMultiplyClassifier Rat 3)) = ((2 : Rat) * 2) * 3 :=
    rightMultiply_evaluation Rat _ _
  exact hvRat.trans (hvalue.trans (by norm_num))

end Types

end LinearHomModuleDualTest

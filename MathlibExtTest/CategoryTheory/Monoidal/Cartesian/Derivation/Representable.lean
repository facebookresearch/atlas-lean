/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Representable
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Algebra.Polynomial.Derivation

/-!
Consumers for internal derivations as a subobject of internal linear maps. The first section, over
commutative ring objects `R` and `A`, assumes only the closed objects and the two equalizers that
the construction uses. The type examples classify the derivative of polynomials over `ℚ` and the
derivative at `0`, a derivation relative to evaluation at `0`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ModuleObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace DerivationRepresentableTest

section Fixed

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] (i : R ⟶ A) [IsRingHom i] (X : C) [ModuleObj A X]

example : algebraModule i = (restrictScalars i).obj (regular A) := algebraModule_eq i

example (M : ModuleObjCat A) : restrictedModule i M.X = (restrictScalars i).obj M :=
  restrictedModule_eq i M

/-- The presheaf of derivation families needs no closed objects or limits. -/
example {P P' : C} (q : P' ⟶ P) (ev : (derivationFamilies i X).obj (Opposite.op P)) :
    ((derivationFamilies i X).map q.op ev).1 = (A ◁ q) ≫ ev.1 := rfl

example {P P' : C} {ev : A ⊗ P ⟶ X} (h : IsLeibnizEvaluation X ev) (q : P' ⟶ P) :
    IsLeibnizEvaluation X ((A ◁ q) ≫ ev) :=
  h.whiskerLeft q

example {P P' : C} {ev : A ⊗ P ⟶ X}
    (h : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev) (q : P' ⟶ P) :
    IsLinearEvaluation (algebraModule i) (restrictedModule i X) ((A ◁ q) ≫ ev) :=
  h.whiskerLeft q

variable [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]

example {W T : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (x y : T ⟶ A) (w : T ⟶ W) :
    lift (lift x y) w ≫ MonoidalClosed.uncurry (f ≫ leibnizLhs i X) =
      linearEvaluationValue (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)
        (x * y) w :=
  leibnizLhs_value f x y w

example {W T : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (x y : T ⟶ A) (w : T ⟶ W) :
    lift (lift x y) w ≫ MonoidalClosed.uncurry (f ≫ leibnizRhs i X) =
      x • linearEvaluationValue (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)
          y w +
        y • linearEvaluationValue
          (linearHomEvaluation (algebraModule i) (restrictedModule i X) f) x w :=
  leibnizRhs_value f x y w

example {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X)) :
    f ≫ leibnizLhs i X = f ≫ leibnizRhs i X ↔
      IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f) :=
  leibniz_iff f

variable [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]

example : derivationsι i X ≫ leibnizLhs i X = derivationsι i X ≫ leibnizRhs i X :=
  derivationsι_leibniz i X

example : Mono (derivationsι i X) := inferInstance

variable {i X} {T : C} (d : T ⟶ derivations i X) (x y : T ⟶ A) (r : T ⟶ R)

example : derivationValue x d =
    evaluationPoints (algebraModule i) (restrictedModule i X) x (d ≫ derivationsι i X) :=
  derivationValue_eq_evaluationPoints x d

/-- Values at an arbitrary parameter object, after substitution along `q`. -/
example {T' : C} (q : T' ⟶ T) :
    q ≫ derivationValue x d = derivationValue (q ≫ x) (q ≫ d) :=
  derivationValue_reindex q x d

example : derivationValue (x + y) d = derivationValue x d + derivationValue y d :=
  derivationValue_add x y d

example : derivationValue ((r ≫ i) * x) d = (r ≫ i) • derivationValue x d :=
  derivationValue_algebraMap_mul r x d

example : derivationValue (x * y) d = x • derivationValue y d + y • derivationValue x d :=
  derivationValue_mul x y d

example : derivationValue 0 d = 0 := derivationValue_zero d

example : derivationValue 1 d = 0 := derivationValue_one d

example : derivationValue (-x) d = -derivationValue x d := derivationValue_neg x d

example : derivationValue (x - y) d = derivationValue x d - derivationValue y d :=
  derivationValue_sub x y d

example : derivationValueAddHom d x = derivationValue x d := derivationValueAddHom_apply d x

/-- Internal `R`-derivations vanish on the scalars. -/
example : derivationValue (r ≫ i) d = 0 := derivationValue_algebraMap r d

/-- Scalars of the form `r ≫ i` act as constants. -/
example : derivationValue ((r ≫ i) * x) d = (r ≫ i) • derivationValue x d :=
  derivationValue_mul_of_derivationValue_eq_zero (r ≫ i) x d (derivationValue_algebraMap r d)

/-- The square of an element: `δ (x * x) = 2 • (x • δ x)`. -/
example : derivationValue (x * x) d = (2 : ℕ) • (x • derivationValue x d) := by
  rw [derivationValue_mul, two_nsmul]

example {d' : T ⟶ derivations i X}
    (h : ∀ ⦃W : C⦄ (q : W ⟶ T) (z : W ⟶ A),
      derivationValue z (q ≫ d) = derivationValue z (q ≫ d')) :
    d = d' :=
  derivations_ext h

example {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (h : IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f))
    (q : T ⟶ W) :
    derivationValue x (q ≫ derivationsLift f h) =
      evaluationPoints (algebraModule i) (restrictedModule i X) x (q ≫ f) :=
  derivationValue_derivationsLift f h q x

example {W : C} (f : W ⟶ linearHom (algebraModule i) (restrictedModule i X))
    (h : IsLeibnizEvaluation X (linearHomEvaluation (algebraModule i) (restrictedModule i X) f)) :
    derivationsLift f h ≫ derivationsι i X = f :=
  derivationsLift_ι f h

variable (i X) in
example : IsLinearEvaluation (algebraModule i) (restrictedModule i X)
    (derivationsEvaluation i X) :=
  derivationsEvaluation_isLinearEvaluation i X

variable (i X) in
example : IsLeibnizEvaluation X (derivationsEvaluation i X) :=
  derivationsEvaluation_isLeibnizEvaluation i X

example {P : C} (ev : A ⊗ P ⟶ X)
    (hlin : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev)
    (hleib : IsLeibnizEvaluation X ev) (q : T ⟶ P) :
    derivationValue x (q ≫ classifyDerivation ev hlin hleib) = linearEvaluationValue ev x q :=
  derivationValue_classifyDerivation ev hlin hleib q x

example {P : C} (ev : A ⊗ P ⟶ X)
    (hlin : IsLinearEvaluation (algebraModule i) (restrictedModule i X) ev)
    (hleib : IsLeibnizEvaluation X ev) :
    (A ◁ classifyDerivation ev hlin hleib) ≫ derivationsEvaluation i X = ev :=
  whiskerLeft_classifyDerivation_derivationsEvaluation ev hlin hleib

example : classifyDerivation ((A ◁ d) ≫ derivationsEvaluation i X)
    ((derivationsEvaluation_isLinearEvaluation i X).whiskerLeft d)
    ((derivationsEvaluation_isLeibnizEvaluation i X).whiskerLeft d) = d :=
  classifyDerivation_whiskerLeft_derivationsEvaluation d

/-- Representability: the bijection sends `d` to its evaluation and is natural. -/
example : ((derivationFamiliesRepresentableBy i X).homEquiv d).1 =
    (A ◁ d) ≫ derivationsEvaluation i X :=
  derivationFamiliesRepresentableBy_homEquiv_coe i X d

example {T' : C} (q : T' ⟶ T) :
    (derivationFamiliesRepresentableBy i X).homEquiv (q ≫ d) =
      (derivationFamilies i X).map q.op ((derivationFamiliesRepresentableBy i X).homEquiv d) :=
  (derivationFamiliesRepresentableBy i X).homEquiv_comp q d

example {P : C} (ev : (derivationFamilies i X).obj (Opposite.op P)) :
    (derivationFamiliesRepresentableBy i X).homEquiv
        ((derivationFamiliesRepresentableBy i X).homEquiv.symm ev) = ev :=
  Equiv.apply_symm_apply _ ev

end Fixed

noncomputable section Types

@[instance_reducible]
private def typeCommRingObj (S : Type) [CommRing S] : CommRingObj (C := Type) S where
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

local instance (S : Type) [CommRing S] : CommRingObj (C := Type) S := typeCommRingObj S

attribute [local instance] ModuleObj.regular

open Polynomial

private lemma typeHom_ext {X Y : Type} {f g : X ⟶ Y} (h : ∀ x, f x = g x) : f = g := by
  ext x
  exact h x

/-- A ring homomorphism of commutative rings as a morphism of internal rings in `Type`. -/
private def ringHomObj {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') : S ⟶ S' := ↾f

private instance {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S') :
    IsRingHom (ringHomObj f) where
  zero_hom := typeHom_ext fun _ ↦ map_zero f
  add_hom := typeHom_ext fun p ↦ map_add f p.1 p.2
  one_hom := typeHom_ext fun _ ↦ map_one f
  mul_hom := typeHom_ext fun p ↦ map_mul f p.1 p.2

/-- The structure map `ℚ ⟶ ℚ[X]`. -/
private abbrev iQ : (ℚ : Type) ⟶ ℚ[X] := ringHomObj (algebraMap ℚ ℚ[X])

/-- The derivative of polynomials, as a classified global internal derivation. -/
private def derivativeObj : PUnit ⟶ derivations iQ ℚ[X] :=
  classifyDerivation (↾fun p : ℚ[X] × PUnit ↦ derivative p.1)
    { map_add := fun x y a ↦ typeHom_ext fun t ↦ by
        change derivative (x t + y t) = derivative (x t) + derivative (y t)
        exact derivative_add
      map_smul := fun r x a ↦ typeHom_ext fun t ↦ by
        change derivative (C (r t) * x t) = C (r t) * derivative (x t)
        rw [derivative_C_mul] }
    { map_mul := fun x y a ↦ typeHom_ext fun t ↦ by
        change derivative (x t * y t) = x t * derivative (y t) + y t * derivative (x t)
        rw [derivative_mul, add_comm, mul_comm (derivative (x t))] }

/-- The classified derivative has value `2 X` at `X²`, at every stage. -/
example {T : Type} (q : T ⟶ PUnit) (t : T) :
    derivationValue (↾fun _ ↦ (Polynomial.X ^ 2 : ℚ[X])) (q ≫ derivativeObj) t =
      2 * Polynomial.X := by
  rw [derivativeObj, derivationValue_classifyDerivation]
  change derivative (Polynomial.X ^ 2 : ℚ[X]) = 2 * Polynomial.X
  rw [derivative_X_sq, map_ofNat]

/-- Evaluation at `0`, a ring map `ℚ[X] ⟶ ℚ` making `ℚ` a `ℚ[X]`-module. -/
private abbrev φ0 : ℚ[X] ⟶ (ℚ : Type) := ringHomObj (Polynomial.evalRingHom 0)

private instance : ModuleObj ℚ[X] ℚ := ModuleObj.scalarRestriction φ0 ℚ

/-- The derivative at `0` satisfies the Leibniz rule relative to evaluation at `0`. -/
private lemma derivativeAtZero_leibniz :
    IsLeibnizEvaluation ℚ (↾fun p : ℚ[X] × PUnit ↦ (derivative p.1).eval 0) :=
  (isLeibnizEvaluation_relative_iff φ0 _).2 fun x y a ↦ typeHom_ext fun t ↦ by
    change (derivative (x t * y t)).eval 0 =
      (derivative (x t)).eval 0 * (y t).eval 0 + (x t).eval 0 * (derivative (y t)).eval 0
    rw [derivative_mul, eval_add, eval_mul, eval_mul]

/-- The derivative at `0`, a global internal derivation of `ℚ[X]` into `ℚ` relative to
evaluation at `0`. -/
private def derivativeAtZero : PUnit ⟶ derivations iQ ℚ :=
  classifyDerivation (↾fun p : ℚ[X] × PUnit ↦ (derivative p.1).eval 0)
    { map_add := fun x y a ↦ typeHom_ext fun t ↦ by
        change (derivative (x t + y t)).eval 0 =
          (derivative (x t)).eval 0 + (derivative (y t)).eval 0
        rw [derivative_add, eval_add]
      map_smul := fun r x a ↦ typeHom_ext fun t ↦ by
        change (derivative (C (r t) * x t)).eval 0 = (C (r t)).eval 0 * (derivative (x t)).eval 0
        rw [derivative_C_mul, eval_mul] }
    derivativeAtZero_leibniz

/-- The relative derivation has value `1` at `X` and `0` at `X²`. -/
example :
    derivationValue (↾fun _ ↦ (Polynomial.X : ℚ[X])) derivativeAtZero PUnit.unit = 1 := by
  rw [← Category.id_comp derivativeAtZero, derivativeAtZero, derivationValue_classifyDerivation]
  change (derivative (Polynomial.X : ℚ[X])).eval 0 = 1
  simp

example :
    derivationValue (↾fun _ ↦ (Polynomial.X ^ 2 : ℚ[X])) derivativeAtZero PUnit.unit = 0 := by
  rw [← Category.id_comp derivativeAtZero, derivativeAtZero, derivationValue_classifyDerivation]
  change (derivative (Polynomial.X ^ 2 : ℚ[X])).eval 0 = 0
  simp

/-- The relative Leibniz rule `δ (x * y) = δ x * φ(y) + φ(x) * δ y` for the arrow
`(f, ⋆) ↦ f′(0)` that `derivativeAtZero` classifies, at every generalized pair of polynomials. -/
example {T : Type} (x y : T ⟶ ℚ[X]) (q : T ⟶ PUnit) :
    linearEvaluationValue (↾fun p : ℚ[X] × PUnit ↦ (derivative p.1).eval 0) (x * y) q =
      linearEvaluationValue (↾fun p : ℚ[X] × PUnit ↦ (derivative p.1).eval 0) x q * (y ≫ φ0) +
        (x ≫ φ0) *
          linearEvaluationValue (↾fun p : ℚ[X] × PUnit ↦ (derivative p.1).eval 0) y q :=
  (isLeibnizEvaluation_relative_iff φ0 _).1 derivativeAtZero_leibniz x y q

end Types

end DerivationRepresentableTest

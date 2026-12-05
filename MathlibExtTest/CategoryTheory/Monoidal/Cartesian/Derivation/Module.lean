/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Derivation.Module
public import Mathlib.CategoryTheory.Monoidal.Closed.Types
public import Mathlib.CategoryTheory.Limits.Types.Equalizers
public import Mathlib.Algebra.Polynomial.Derivation

/-!
Consumers for the module structures on internal derivations. The first sections, over commutative
ring objects `R` and `A`, assume only the closed objects and equalizers that the constructions use.
The type examples add and scale the classified derivative of polynomials over `ℚ`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory ModuleObjCat
open scoped AddMonObj MonObj RingObj CommRingObj ModuleObj

universe v u

namespace DerivationModuleTest

section Arithmetic

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i] {X P : C} [ModuleObj A X]
  {f g : A ⊗ P ⟶ X}

example : IsLeibnizEvaluation X (0 : A ⊗ P ⟶ X) := IsLeibnizEvaluation.zero X P

example (hf : IsLeibnizEvaluation X f) (hg : IsLeibnizEvaluation X g) :
    IsLeibnizEvaluation X (f - g) := by
  rw [sub_eq_add_neg]
  exact hf.add hg.neg

example (c : P ⟶ A) (hf : IsLeibnizEvaluation X f) :
    IsLeibnizEvaluation X ((snd A P ≫ c) • f) :=
  hf.smul c

example (c : P ⟶ A) (hf : IsLinearEvaluation (algebraModule i) (restrictedModule i X) f) :
    IsLinearEvaluation (algebraModule i) (restrictedModule i X) ((snd A P ≫ c) • f) :=
  hf.algebraSMul c

end Arithmetic

section Fixed

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R A : C} [CommRingObj R] [CommRingObj A] {i : R ⟶ A} [IsRingHom i] {X : C} [ModuleObj A X]
  [Closed A] [Closed (A ⊗ A)] [Closed (R ⊗ A)]
  [HasEqualizer (lawLhs (algebraModule i) (restrictedModule i X))
    (lawRhs (algebraModule i) (restrictedModule i X))]
  [HasEqualizer (leibnizLhs i X) (leibnizRhs i X)]
  {T : C} (d d₁ d₂ : T ⟶ derivations i X) (x a b : T ⟶ A)

/-- The pointwise operations make the internal derivations an internal `A`-module. -/
example : ModuleObj A (derivations i X) := derivationsModuleObj

example : (derivationsModuleObj (i := i) (X := X)).toModObj.smul = derivationsSMul i X := rfl

example (q : T ⟶ 𝟙_ C) : derivationValue x (q ≫ derivationsZero i X) = 0 :=
  derivationValue_derivationsZero q x

example (q : T ⟶ derivations i X ⊗ derivations i X) :
    derivationValue x (q ≫ derivationsAdd i X) =
      derivationValue x (q ≫ fst _ _) + derivationValue x (q ≫ snd _ _) :=
  derivationValue_derivationsAdd q x

example : derivationValue x (d ≫ derivationsNeg i X) = -derivationValue x d :=
  derivationValue_derivationsNeg d x

example (q : T ⟶ A ⊗ derivations i X) :
    derivationValue x (q ≫ derivationsSMul i X) =
      (q ≫ fst _ _) • derivationValue x (q ≫ snd _ _) :=
  derivationValue_derivationsSMul q x

example : derivationValue x (0 : T ⟶ derivations i X) = 0 := derivationValue_derivation_zero x

example : derivationValue x (d₁ + d₂) = derivationValue x d₁ + derivationValue x d₂ :=
  derivationValue_derivation_add x d₁ d₂

example : derivationValue x (-d) = -derivationValue x d := derivationValue_derivation_neg x d

example : derivationValue x (d₁ - d₂) = derivationValue x d₁ - derivationValue x d₂ :=
  derivationValue_derivation_sub x d₁ d₂

example : derivationValue x (a • d) = a • derivationValue x d :=
  derivationValue_derivation_smul x a d

/-- The `A`-module laws hold for generalized derivations at every stage. -/
example : (a * b) • d = a • b • d := mul_smul a b d

example : a • (d₁ + d₂) = a • d₁ + a • d₂ := smul_add a d₁ d₂

example : (a + b) • d = a • d + b • d := add_smul a b d

example : d₁ + d₂ = d₂ + d₁ := add_comm d₁ d₂

/-- A scaled derivation is again a derivation: its value obeys the Leibniz rule. -/
example (y : T ⟶ A) :
    derivationValue (x * y) (a • d) =
      x • derivationValue y (a • d) + y • derivationValue x (a • d) :=
  derivationValue_mul x y (a • d)

/-- The `R`-module of derivations is the restriction of the `A`-module, and its inclusion into
the pointwise `R`-module of linear maps has carrier the inclusion `derivationsι`. -/
example : (derivationsModuleι (i := i) (X := X)).hom = derivationsι i X := derivationsModuleι_hom

/-- The inclusion is `R`-linear on generalized elements, where `R` acts on derivations through `i`:
`r • δ = (r ≫ i) • δ`. -/
example (r : T ⟶ R) (e : T ⟶ derivations i X) :
    letI := (restrictedModule i (derivations i X)).moduleObj
    (derivationsModuleι (i := i) (X := X)).linearMap T (r • e) =
      r • (derivationsModuleι (i := i) (X := X)).linearMap T e := by
  let := (restrictedModule i (derivations i X)).moduleObj
  exact map_smul _ r e

example (r : T ⟶ R) (e : T ⟶ derivations i X) :
    letI := (restrictedModule i (derivations i X)).moduleObj
    r • e = (r ≫ i) • e := by
  let := (restrictedModule i (derivations i X)).moduleObj
  exact Mod.scalarRestriction_point_smul i r e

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

private def iQ : (ℚ : Type) ⟶ ℚ[X] := ↾(algebraMap ℚ ℚ[X])

private instance : IsRingHom iQ where
  zero_hom := typeHom_ext fun _ ↦ map_zero (algebraMap ℚ ℚ[X])
  add_hom := typeHom_ext fun p ↦ map_add (algebraMap ℚ ℚ[X]) p.1 p.2
  one_hom := typeHom_ext fun _ ↦ map_one (algebraMap ℚ ℚ[X])
  mul_hom := typeHom_ext fun p ↦ map_mul (algebraMap ℚ ℚ[X]) p.1 p.2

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

private lemma derivativeObj_value (x : PUnit ⟶ ℚ[X]) :
    derivationValue x derivativeObj PUnit.unit = derivative (x PUnit.unit) := by
  rw [← Category.id_comp derivativeObj, derivativeObj, derivationValue_classifyDerivation]
  rfl

/-- The constant generalized element `f : PUnit ⟶ ℚ[X]`. -/
private def const (f : ℚ[X]) : PUnit ⟶ ℚ[X] := ↾fun _ ↦ f

/-- Scaling the derivative by `X` multiplies its values by `X`: `(X • d/dX)(X²) = 2 X²`. -/
example :
    derivationValue (const (Polynomial.X ^ 2)) (const Polynomial.X • derivativeObj) PUnit.unit =
      2 * Polynomial.X ^ 2 := by
  rw [derivationValue_derivation_smul]
  change Polynomial.X * derivationValue (const (Polynomial.X ^ 2)) derivativeObj PUnit.unit = _
  rw [derivativeObj_value]
  change Polynomial.X * derivative (Polynomial.X ^ 2 : ℚ[X]) = 2 * Polynomial.X ^ 2
  rw [derivative_X_sq, map_ofNat]
  ring

/-- The sum of the derivative and its `X`-multiple has value `(1 + X) • f'`. -/
example (f : ℚ[X]) :
    derivationValue (const f) (derivativeObj + const Polynomial.X • derivativeObj) PUnit.unit =
      (1 + Polynomial.X) * derivative f := by
  rw [derivationValue_derivation_add, derivationValue_derivation_smul]
  change derivationValue (const f) derivativeObj PUnit.unit +
      Polynomial.X * derivationValue (const f) derivativeObj PUnit.unit = _
  rw [derivativeObj_value]
  change derivative f + Polynomial.X * derivative f = _
  ring

/-- The zero derivation is not the derivative: they differ at `X`. -/
example : (0 : PUnit ⟶ derivations iQ ℚ[X]) ≠ derivativeObj := by
  intro h
  have hv := congrArg (fun d ↦ derivationValue (const Polynomial.X) d PUnit.unit) h
  simp only [derivationValue_derivation_zero, derivativeObj_value] at hv
  change (0 : ℚ[X]) = derivative Polynomial.X at hv
  rw [derivative_X] at hv
  exact zero_ne_one hv

end Types

end DerivationModuleTest

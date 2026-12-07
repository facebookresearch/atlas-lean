/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DifferentiationRules

/-!
Consumer tests for the rules of differentiation, under the named Kock–Lawvere axiom for an abstract
commutative ring object (no concrete model of the axiom is asserted, and `2` is not inverted). The
rules are used on two abstract invariant subobjects `U` and `V`, on the line itself, and on
families with arbitrary parameters. The chain rule is checked against the product rule on
`x ↦ (x * x) * (x * x)`, and the second derivative of `x ↦ x * x * x` is `x ↦ 6 x`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed KockLawvere
open CartesianMonoidalCategory (fst snd toUnit lift lift_fst lift_snd)
open scoped AddMonObj RingObj CommRingObj

universe v u

noncomputable section

namespace DifferentiationRulesTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

section Abstract

variable {U V : C} {u : U ⟶ R} {v : V ⟶ R} [Mono u] [Mono v] [IsInvariantUnderInfinitesimals u]
  [IsInvariantUnderInfinitesimals v]

example (f h : U ⟶ R) :
    derivative u (f - h * f) = derivative u f - (derivative u h * f + h * derivative u f) := by
  rw [derivative_sub, derivative_mul]

example (f : U ⟶ R) : derivative u (-f + 0) = -derivative u f := by
  rw [derivative_add, derivative_neg, derivative_zero, add_zero]

/-- The scalar rule and the derivative of constants, for a scalar `r : 𝟙_ C ⟶ R`. -/
example (r : 𝟙_ C ⟶ R) (f : U ⟶ R) :
    derivative u ((toUnit U ≫ r) * f + toUnit U ≫ r) = (toUnit U ≫ r) * derivative u f := by
  rw [derivative_add, derivative_toUnit_comp_mul, derivative_toUnit_comp, add_zero]

example : derivative u (1 : U ⟶ R) = 0 := derivative_one

/-- The inclusion has derivative `1`, so its square has derivative `2 u`. -/
example : derivative u (u * u) = u + u := by
  rw [derivative_mul, derivative_self, one_mul, mul_one]

example : derivative (𝟙 R) (𝟙 R) = 1 := derivative_id

/-- The chain rule along `g : V ⟶ U`, and the translation identity behind it. -/
example (g : V ⟶ U) (f : U ⟶ R) :
    derivative v (g ≫ f) = (g ≫ derivative u f) * derivative v (g ≫ u) :=
  derivative_comp g f

example (g : V ⟶ U) :
    translate v ≫ g = lift (fst V _ ≫ g) ((fst V (firstOrderInfinitesimals R) ≫
      derivative v (g ≫ u)) • snd V (firstOrderInfinitesimals R)) ≫ translate u :=
  translate_comp_eq_lift_comp_translate g

/-- The chain rule along the inclusion `u` itself: differentiating `u ≫ f` on `U` as a subobject of
`R` gives `f'` on `R` restricted to `U`. -/
example (f : R ⟶ R) : derivative u (u ≫ f) = u ≫ derivative (𝟙 R) f := by
  rw [derivative_comp (u := 𝟙 R) u f, Category.comp_id, derivative_self, mul_one]

end Abstract

section WithoutMono

variable {U : C} {u : U ⟶ R} [IsInvariantUnderInfinitesimals u] {T : C}

/-- The scalar rules and the self-coordinate rule for families hold along any chosen translation,
with no monomorphism hypothesis. -/
example (r : 𝟙_ C ⟶ R) (f : U ⟶ R) :
    derivative u ((toUnit U ≫ r) * f) = (toUnit U ≫ r) * derivative u f :=
  derivative_toUnit_comp_mul r f

example (r : T ⟶ R) (F : T ⊗ U ⟶ R) :
    familyDerivative u ((fst T U ≫ r) * F) = (fst T U ≫ r) * familyDerivative u F :=
  familyDerivative_fst_comp_mul r F

example : familyDerivative u (snd T U ≫ u) = 1 := familyDerivative_snd_comp_self

/-- The family `(t, x) ↦ r t * u x` has derivative `r t`, without a monomorphism hypothesis. -/
example (r : T ⟶ R) : familyDerivative u ((fst T U ≫ r) * (snd T U ≫ u)) = fst T U ≫ r := by
  rw [familyDerivative_fst_comp_mul, familyDerivative_snd_comp_self, mul_one]

end WithoutMono

section Line

/-- The chain rule agrees with the product rule on `x ↦ (x * x) * (x * x)`, the composite of
`g = x ↦ x * x` with `f = y ↦ y * y`: both give `4 x³`. -/
example :
    derivative (𝟙 R) ((𝟙 R * 𝟙 R) ≫ (𝟙 R * 𝟙 R)) = (1 + 1 + 1 + 1) * (𝟙 R * 𝟙 R * 𝟙 R) := by
  rw [derivative_comp (u := 𝟙 R) (𝟙 R * 𝟙 R) (𝟙 R * 𝟙 R), Category.comp_id, derivative_mul,
    derivative_id]
  simp only [AddMonObj.comp_add, MonObj.comp_mul, MonObj.comp_one, Category.comp_id]
  ring

example :
    derivative (𝟙 R) ((𝟙 R * 𝟙 R) * (𝟙 R * 𝟙 R)) = (1 + 1 + 1 + 1) * (𝟙 R * 𝟙 R * 𝟙 R) := by
  rw [derivative_mul, derivative_mul, derivative_id]
  ring

/-- The second derivative of `x ↦ x * x * x` is `x ↦ 6 x`. -/
example :
    derivative (𝟙 R) (derivative (𝟙 R) (𝟙 R * 𝟙 R * 𝟙 R)) = (1 + 1 + 1 + 1 + 1 + 1) * 𝟙 R := by
  simp only [derivative_mul, derivative_add, derivative_id, one_mul, mul_one]
  ring

end Line

section Families

variable {U V : C} {u : U ⟶ R} {v : V ⟶ R} [Mono u] [Mono v] [IsInvariantUnderInfinitesimals u]
  [IsInvariantUnderInfinitesimals v] {T : C}

/-- A scalar depending on the parameters scales the derivative; it is constant in the variable. -/
example (r : T ⟶ R) (F G : T ⊗ U ⟶ R) :
    familyDerivative u ((fst T U ≫ r) * F + G) =
      (fst T U ≫ r) * familyDerivative u F + familyDerivative u G := by
  rw [familyDerivative_add, familyDerivative_fst_comp_mul]

example (r : T ⟶ R) : familyDerivative u (fst T U ≫ r) = 0 := familyDerivative_fst_comp r

/-- The family `(t, x) ↦ r t * u x` has derivative `r t`. -/
example (r : T ⟶ R) : familyDerivative u ((fst T U ≫ r) * (snd T U ≫ u)) = fst T U ≫ r := by
  rw [familyDerivative_fst_comp_mul, familyDerivative_snd_comp_self, mul_one]

example (F G : T ⊗ U ⟶ R) :
    familyDerivative u (F * G) = familyDerivative u F * G + F * familyDerivative u G :=
  familyDerivative_mul F G

/-- For a family of maps `g : T ⊗ V ⟶ U`, `g (t, y + d) = g (t, y) + d * ∂(g ≫ u) (t, y)` in
`T ⊗ U`, over `T`. -/
example (g : T ⊗ V ⟶ U) :
    (α_ T V _).hom ≫ (T ◁ translate v) ≫ lift (fst T V) g =
      lift (fst _ (firstOrderInfinitesimals R) ≫ lift (fst T V) g)
        ((fst (T ⊗ V) (firstOrderInfinitesimals R) ≫ familyDerivative v (g ≫ u)) •
          snd (T ⊗ V) (firstOrderInfinitesimals R)) ≫ (α_ T U _).hom ≫ (T ◁ translate u) :=
  associator_comp_translate_comp_lift_eq g

/-- The chain rule for a family of maps `g : T ⊗ V ⟶ U`. -/
example (g : T ⊗ V ⟶ U) (F : T ⊗ U ⟶ R) :
    familyDerivative v (lift (fst T V) g ≫ F) =
      (lift (fst T V) g ≫ familyDerivative u F) * familyDerivative v (g ≫ u) :=
  familyDerivative_lift_comp g F

/-- For a family that does not depend on the parameters, the chain rule for families is the chain
rule. -/
example (g : V ⟶ U) (f : U ⟶ R) :
    familyDerivative v (lift (fst T V) (snd T V ≫ g) ≫ snd T U ≫ f) =
      snd T V ≫ ((g ≫ derivative u f) * derivative v (g ≫ u)) := by
  rw [CartesianMonoidalCategory.lift_snd_assoc, Category.assoc, familyDerivative_snd_comp,
    derivative_comp (u := u)]

end Families

section Derivations

variable {U : C} (u : U ⟶ R) [Mono u] [IsInvariantUnderInfinitesimals u]

example (T : C) (r : T ⟶ R) : fstCompRingHom R T U r = fst T U ≫ r := rfl

example (r : 𝟙_ C ⟶ R) : toUnitCompRingHom R U r = toUnit U ≫ r := rfl

/-- Mathlib's derivation API applies: the Leibniz rule, linearity over functions of the
parameters, and the vanishing on functions of the parameters (`algebraMap`). -/
example (T : C) (r : T ⟶ R) (F G : T ⊗ U ⟶ R) :
    letI := (fstCompRingHom R T U).toAlgebra
    familyDerivation u T (r • F * G) =
      r • (F • familyDerivation u T G + G • familyDerivation u T F) := by
  let := (fstCompRingHom R T U).toAlgebra
  rw [smul_mul_assoc, Derivation.map_smul, Derivation.leibniz]

example (T : C) (r : T ⟶ R) :
    letI := (fstCompRingHom R T U).toAlgebra
    familyDerivation u T (algebraMap (T ⟶ R) (T ⊗ U ⟶ R) r) = 0 := by
  let := (fstCompRingHom R T U).toAlgebra
  exact Derivation.map_algebraMap _ r

example (T : C) (F : T ⊗ U ⟶ R) :
    letI := (fstCompRingHom R T U).toAlgebra
    familyDerivation u T F = familyDerivative u F :=
  familyDerivation_apply u F

example (r : 𝟙_ C ⟶ R) (f : U ⟶ R) :
    letI := (toUnitCompRingHom R U).toAlgebra
    derivation u (r • f) = r • derivation u f := by
  let := (toUnitCompRingHom R U).toAlgebra
  exact Derivation.map_smul _ r f

example (f : U ⟶ R) :
    letI := (toUnitCompRingHom R U).toAlgebra
    derivation u (f * f) = f • derivation u f + f • derivation u f := by
  let := (toUnitCompRingHom R U).toAlgebra
  exact Derivation.leibniz _ f f

example (f : U ⟶ R) :
    letI := (toUnitCompRingHom R U).toAlgebra
    derivation u f = derivative u f :=
  derivation_apply u f

end Derivations

section Summary

variable {U V : C} (u : U ⟶ R) (v : V ⟶ R) [Mono u] [Mono v] [IsInvariantUnderInfinitesimals u]
  [IsInvariantUnderInfinitesimals v]

/-- The bundled rules: the chain rule clause, the parameterized scalar clause, the identity of `R`
and the self-coordinate clauses. -/
example (T : C) (g : V ⟶ U) (f : U ⟶ R) (r : T ⟶ R) (F : T ⊗ U ⟶ R) :
    derivative v (g ≫ f) = (g ≫ derivative u f) * derivative v (g ≫ u) ∧
      familyDerivative u ((fst T U ≫ r) * F) = (fst T U ≫ r) * familyDerivative u F := by
  obtain ⟨-, -, -, hchain, -, -, -, -, hscalar, -⟩ := rules_of_differentiation u v T
  exact ⟨hchain g f, hscalar r F⟩

example (T : C) :
    derivative u u = 1 ∧ derivative (𝟙 R) (𝟙 R) = 1 ∧ familyDerivative u (snd T U ≫ u) = 1 := by
  obtain ⟨-, -, -, -, hself, hid, -, -, -, -, -, hfself, -⟩ := rules_of_differentiation u v T
  exact ⟨hself, hid, hfself⟩

end Summary

end DifferentiationRulesTest

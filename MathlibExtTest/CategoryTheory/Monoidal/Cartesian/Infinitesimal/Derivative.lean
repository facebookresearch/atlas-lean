/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.Derivative
public import MathlibExtTest.CategoryTheory.Monoidal.Cartesian.Infinitesimal.SquareZero

/-!
Consumer tests for slopes and the derivative. The invariance and translation statements need only
a ring object and its equalizer; they are also computed in `Type` over `ZMod 4`, where the
translation of `ZMod 4` sends `(1, 2)` to `3`. The slope and derivative statements assume the named
Kock–Lawvere axiom for an abstract commutative ring object; no concrete model of the axiom is
asserted. They check the defining identity at arbitrary parameters, the formula through `τ_U`, the
derivative of `x ↦ x * x` and of the family `(t, x) ↦ t * x`, and the naturality of family
derivatives in the parameters.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed KockLawvere
open CartesianMonoidalCategory (fst snd toUnit lift lift_fst lift_snd)
open scoped AddMonObj RingObj CommRingObj

universe v u

noncomputable section

namespace DerivativeTest

section Translation

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [RingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  {U : C} (u : U ⟶ R) [IsInvariantUnderInfinitesimals u]

open firstOrderInfinitesimals

example : translate u ≫ u = fst U _ ≫ u + snd U _ ≫ ι R := translate_comp u

example {T : C} (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R) :
    lift x d ≫ translate u ≫ u = x ≫ u + d ≫ ι R :=
  lift_comp_translate_comp x d

example [Mono u] : lift (𝟙 U) (toUnit U ≫ zero R) ≫ translate u = 𝟙 U :=
  lift_zero_comp_translate u

/-- Any factorization of `x + d` through a monomorphism is the translation. -/
example [Mono u] (t : U ⊗ firstOrderInfinitesimals R ⟶ U)
    (ht : t ≫ u = fst U _ ≫ u + snd U _ ≫ ι R) : t = translate u :=
  eq_translate u ht

example : translate (𝟙 R) = fst R _ + snd R _ ≫ ι R := translate_id

end Translation

section Slope

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

open firstOrderInfinitesimals

/-- Every family has its affine expansion, at an arbitrary parameter object. -/
example {T : C} (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    fst T _ ≫ (lift (𝟙 T) (toUnit T ≫ zero R) ≫ F) + (snd T _ ≫ ι R) * (fst T _ ≫ slopeOf F) =
      F :=
  fst_comp_add_slopeOf F

example {T : C} (a b : T ⟶ R) :
    slopeOf (fst T _ ≫ a + (snd T _ ≫ ι R) * (fst T _ ≫ b)) = b :=
  slopeOf_eq rfl

/-- The slope of `(t, d) ↦ d * d` is zero, and that of `(t, d) ↦ a t + d` is one. -/
example {T : C} : slopeOf ((snd T _ ≫ ι R) * (snd T _ ≫ ι R)) = 0 := by
  rw [comp_ι_mul_comp_ι, slopeOf_zero]

example {T : C} (a : T ⟶ R) : slopeOf (fst T _ ≫ a + snd T _ ≫ ι R) = 1 := by
  rw [slopeOf_add, slopeOf_fst_comp, slopeOf_snd_comp_ι, zero_add]

/-- The product rule for slopes: `(t, d) ↦ (a t + d) * (c t + d)` has slope `a + c`. -/
example {T : C} (a c : T ⟶ R) :
    slopeOf ((fst T _ ≫ a + snd T _ ≫ ι R) * (fst T _ ≫ c + snd T _ ≫ ι R)) = a + c := by
  rw [slopeOf_mul]
  simp [AddMonObj.comp_add]

example {T : C} (r : T ⟶ R) (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf ((fst T _ ≫ r) * F) = r * slopeOf F :=
  slopeOf_fst_comp_mul r F

example {T : C} (F G : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    slopeOf (F - -G) = slopeOf F + slopeOf G := by
  rw [slopeOf_sub, slopeOf_neg, sub_neg_eq_add]

/-- Slopes are natural in the parameters. -/
example {T T' : C} (q : T' ⟶ T) (F : T ⊗ firstOrderInfinitesimals R ⟶ R) :
    q ≫ slopeOf F = slopeOf ((q ▷ _) ≫ F) :=
  comp_slopeOf q F

end Slope

section Derivative

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]
  {U : C} (u : U ⟶ R) [Mono u] [IsInvariantUnderInfinitesimals u]

open firstOrderInfinitesimals

example (f : U ⟶ R) :
    translate u ≫ f = fst U _ ≫ f + (snd U _ ≫ ι R) * (fst U _ ≫ derivative u f) :=
  translate_comp_eq f

example {T : C} (f : U ⟶ R) (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R) :
    lift x d ≫ translate u ≫ f = x ≫ f + (d ≫ ι R) * (x ≫ derivative u f) :=
  lift_comp_translate_comp_eq f x d

example (f g : U ⟶ R) (h : translate u ≫ f = fst U _ ≫ f + (snd U _ ≫ ι R) * (fst U _ ≫ g)) :
    derivative u f = g :=
  derivative_eq h

/-- The formula `f' = τ_U ≫ (ihom D).map f ≫ slope R`, and `τ_U x` passes through `x`. -/
example (f : U ⟶ R) :
    derivative u f = transposeTranslate u ≫ (ihom _).map f ≫ slope R :=
  derivative_eq_transposeTranslate f

example : transposeTranslate u ≫ MonoidalClosed.evalAt (zero R) U = 𝟙 U :=
  transposeTranslate_comp_evalAt

example {T : C} (q : T ⟶ U) (f : U ⟶ R) :
    q ≫ derivative u f = slopeOf ((q ▷ _) ≫ translate u ≫ f) :=
  comp_derivative q f

/-- The derivative of `x ↦ x * x` on `R` is `x ↦ x + x`, computed from the defining identity:
`(x + d) * (x + d) = x * x + d * (x + x)` because `d * d = 0`. -/
example : derivative (𝟙 R) (𝟙 R * 𝟙 R) = 𝟙 R + 𝟙 R := by
  apply derivative_eq
  have hd := comp_ι_mul_comp_ι R (snd R (firstOrderInfinitesimals R))
  simp only [MonObj.comp_mul, AddMonObj.comp_add, Category.comp_id, translate_id]
  linear_combination hd

/-- The derivative of the family `(t, x) ↦ t * x` in `x` is `(t, x) ↦ t`. -/
example : familyDerivative (𝟙 R) (fst R R * snd R R) = fst R R := by
  apply familyDerivative_eq
  simp only [MonObj.comp_mul, translate_id]
  simp [AddMonObj.comp_add]
  ring

example {T : C} (F : T ⊗ U ⟶ R) :
    (α_ T U _).hom ≫ (T ◁ translate u) ≫ F =
      fst _ _ ≫ F + (snd _ _ ≫ ι R) * (fst _ _ ≫ familyDerivative u F) :=
  associator_comp_translate_comp_eq F

example {T T' : C} (q : T' ⟶ T) (F : T ⊗ U ⟶ R) :
    familyDerivative u ((q ▷ U) ≫ F) = (q ▷ U) ≫ familyDerivative u F :=
  familyDerivative_whiskerRight_comp q F

example {T : C} (f : U ⟶ R) : familyDerivative u (snd T U ≫ f) = snd T U ≫ derivative u f :=
  familyDerivative_snd_comp f

example (f : U ⟶ R) :
    derivative u f = lift (toUnit U) (𝟙 U) ≫ familyDerivative u (snd (𝟙_ C) U ≫ f) :=
  derivative_eq_lift_comp_familyDerivative f

example {T : C} : lift (𝟙 (T ⊗ U)) (toUnit _ ≫ zero R) ≫ (α_ T U _).hom ≫ (T ◁ translate u) =
    𝟙 _ :=
  lift_zero_comp_associator_comp_whiskerLeft_translate

end Derivative

section WithoutMono

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

open firstOrderInfinitesimals

/-- The first projection `R ⊗ R ⟶ R` is invariant under addition of `D`, with a translation that
moves the first coordinate; it need not be a monomorphism, and the translation is not unique. -/
instance : IsInvariantUnderInfinitesimals (fst R R) :=
  ⟨⟨lift (fst _ _ ≫ fst R R + snd _ _ ≫ ι R) (fst _ _ ≫ snd R R), by simp⟩⟩

/-- The naturality and comparison statements hold along any chosen translation, here that of the
first projection, with no monomorphism hypothesis. -/
example {T T' : C} (q : T' ⟶ T) (F : T ⊗ (R ⊗ R) ⟶ R) :
    familyDerivative (fst R R) ((q ▷ _) ≫ F) = (q ▷ _) ≫ familyDerivative (fst R R) F :=
  familyDerivative_whiskerRight_comp q F

example {T : C} (f : R ⊗ R ⟶ R) :
    familyDerivative (fst R R) (snd T (R ⊗ R) ≫ f) = snd T (R ⊗ R) ≫ derivative (fst R R) f :=
  familyDerivative_snd_comp f

example (f : R ⊗ R ⟶ R) :
    derivative (fst R R) f =
      CartesianMonoidalCategory.lift (toUnit _) (𝟙 _) ≫
        familyDerivative (fst R R) (snd (𝟙_ C) (R ⊗ R) ≫ f) :=
  derivative_eq_lift_comp_familyDerivative f

/-- Along the chosen translation of the first projection, the first coordinate has derivative
`1`, whatever the translation does to the second coordinate. -/
example : derivative (fst R R) (fst R R) = 1 :=
  derivative_eq (by rw [translate_comp, MonObj.comp_one, mul_one])

end WithoutMono

section Types

attribute [local instance] PointwiseRingTest.typeCommRingObj

open firstOrderInfinitesimals

/-- In `Type` over `ZMod 4`, the translation of `ZMod 4` sends `x` and the infinitesimal `2` to
`x + 2`. -/
theorem ι_twoD : ι (ZMod 4) (SquareZeroTest.twoD PUnit.unit) = 2 :=
  congrArg (fun f : 𝟙_ Type ⟶ ZMod 4 ↦ f PUnit.unit)
    (lift_ι SquareZeroTest.two SquareZeroTest.two_mul_two)

example (x : ZMod 4) : translate (𝟙 (ZMod 4)) (x, SquareZeroTest.twoD PUnit.unit) = x + 2 := by
  rw [translate_id]
  change x + ι (ZMod 4) (SquareZeroTest.twoD PUnit.unit) = x + 2
  rw [ι_twoD]

example : translate (𝟙 (ZMod 4)) (1, SquareZeroTest.twoD PUnit.unit) = 3 := by
  rw [translate_id]
  change 1 + ι (ZMod 4) (SquareZeroTest.twoD PUnit.unit) = 3
  rw [ι_twoD]
  decide

/-- The first projection of `ZMod 4 × ZMod 4` is invariant under addition of `D` but is not a
monomorphism, so invariant morphisms need not be subobjects. -/
example : ¬ Mono (fst (ZMod 4) (ZMod 4)) := by
  intro h
  have h' := (mono_iff_injective (fst (ZMod 4) (ZMod 4))).1 h
  have := h' (a₁ := ((0 : ZMod 4), (0 : ZMod 4))) (a₂ := ((0 : ZMod 4), (1 : ZMod 4))) rfl
  exact absurd (congrArg Prod.snd this) (by decide)

end Types

end DerivativeTest

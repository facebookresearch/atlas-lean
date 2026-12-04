/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DerivativeAlongPaths
public import MathlibExt.CategoryTheory.Monoidal.Cartesian.Infinitesimal.DifferentiationRules

/-!
Consumer tests for derivatives along infinitesimal paths, the internal derivative, derivatives on
`U_D` for arbitrary subobjects, and partial derivatives on `R^J`, under the named Kock–Lawvere axiom
for an abstract commutative ring object (no concrete model of the axiom is asserted). The internal
derivative computes `x ↦ x + x` at the function `x ↦ x * x`; the partial derivatives of the first
coordinate `π₀` of `R²` are `∂₀ π₀ = 1` and `∂₁ π₀ = 0`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory Limits MonoidalClosed KockLawvere
open CartesianMonoidalCategory (fst snd toUnit lift lift_fst lift_snd)
open scoped AddMonObj RingObj CommRingObj

universe v u

noncomputable section

namespace DerivativeAlongPathsTest

variable {C : Type u} [Category.{v} C] [CartesianMonoidalCategory C] [BraidedCategory C]
  {R : C} [CommRingObj R] [HasEqualizer (𝟙 R * 𝟙 R) (0 : R ⟶ R)]
  [Closed (firstOrderInfinitesimals R)] [KockLawvere R]

open firstOrderInfinitesimals

section Paths

variable {U : C}

example {X Y Z : C} [Closed X] (p : 𝟙_ C ⟶ X) (g : Y ⟶ Z) :
    (ihom X).map g ≫ evalAt p Z = evalAt p Y ≫ g :=
  map_comp_evalAt p g

example {T : C} (f : U ⟶ R) (p : T ⟶ (ihom (firstOrderInfinitesimals R)).obj U) :
    uncurry (p ≫ (ihom _).map f) = snd _ T ≫ (p ≫ evalAt (zero R) U ≫ f) +
      (fst _ T ≫ ι R) * (snd _ T ≫ p ≫ pathDerivative f) :=
  uncurry_comp_map_eq f p

/-- The slope of the affine family `lift a b ≫ α` is read off its expansion. -/
example {T : C} (a b : T ⟶ R) : (lift a b ≫ affineMap (ι R)) ≫ slope R = b :=
  comp_slope_eq (uncurry_lift_comp_affineMap a b)

example (u : U ⟶ R) [IsInvariantUnderInfinitesimals u] (f : U ⟶ R) :
    derivative u f = transposeTranslate u ≫ pathDerivative f :=
  derivative_eq_transposeTranslate_comp_pathDerivative u f

end Paths

section Internal

variable {U : C} {u : U ⟶ R} [Mono u] [IsInvariantUnderInfinitesimals u] [Closed U]

example {T : C} (y : T ⟶ U) (f : T ⟶ (ihom U).obj R) :
    lift y (𝟙 T) ≫ uncurry f =
      lift f y ≫ lift (snd ((ihom U).obj R) U) (fst ((ihom U).obj R) U) ≫
        uncurry (𝟙 ((ihom U).obj R)) :=
  lift_comp_uncurry y f

example {T : C} (f : T ⟶ (ihom U).obj R) (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R) :
    lift (lift x d ≫ translate u) (𝟙 T) ≫ uncurry f =
      lift x (𝟙 T) ≫ uncurry f + (d ≫ ι R) * (lift f x ≫ internalDerivative u) :=
  lift_translate_comp_uncurry_eq f x d

/-- The internal derivative is the unique morphism satisfying the uniform identity: any candidate
`Φ` with `f (x + d) = f x + d * Φ (f, x)` at all generalized elements, over all parameter
objects, is the internal derivative. -/
example (Φ : (ihom U).obj R ⊗ U ⟶ R)
    (law : ∀ {T : C} (f : T ⟶ (ihom U).obj R) (x : T ⟶ U) (d : T ⟶ firstOrderInfinitesimals R),
      lift (lift x d ≫ translate u) (𝟙 T) ≫ uncurry f =
        lift x (𝟙 T) ≫ uncurry f + (d ≫ ι R) * (lift f x ≫ Φ)) :
    internalDerivative u = Φ :=
  internalDerivative_eq law

example {T : C} (F : T ⊗ U ⟶ R) :
    (curry ((β_ U T).hom ≫ F) ▷ U) ≫ internalDerivative u = familyDerivative u F :=
  whiskerRight_comp_internalDerivative F

example (f : U ⟶ R) :
    lift (toUnit U ≫ curry' f) (𝟙 U) ≫ internalDerivative u = derivative u f :=
  lift_curry'_comp_internalDerivative f

/-- At the function `x ↦ x * x` of the line, the internal derivative is `x ↦ x + x`. -/
example [Closed R] :
    lift (toUnit R ≫ curry' (𝟙 R * 𝟙 R)) (𝟙 R) ≫ internalDerivative (𝟙 R) = 𝟙 R + 𝟙 R := by
  rw [lift_curry'_comp_internalDerivative, derivative_mul, derivative_id, one_mul, mul_one]

section WithoutMono

variable {u' : U ⟶ R} [IsInvariantUnderInfinitesimals u']

/-- The comparisons with family derivatives and derivatives hold along any chosen translation,
with no monomorphism hypothesis. -/
example {T : C} (F : T ⊗ U ⟶ R) :
    (curry ((β_ U T).hom ≫ F) ▷ U) ≫ internalDerivative u' = familyDerivative u' F :=
  whiskerRight_comp_internalDerivative F

example (f : U ⟶ R) :
    lift (toUnit U ≫ curry' f) (𝟙 U) ≫ internalDerivative u' = derivative u' f :=
  lift_curry'_comp_internalDerivative f

end WithoutMono

end Internal

section Along

variable {E U : C} (τ : E ⟶ (ihom (firstOrderInfinitesimals R)).obj E) (u : U ⟶ E)
  [HasPullback ((ihom (firstOrderInfinitesimals R)).map u) τ]

example (hτ : τ ≫ evalAt (zero R) E = 𝟙 E) : basePoint τ u ≫ u = pullback.snd _ _ :=
  basePoint_comp hτ

example (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) τ ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint τ u ≫ f) + (fst _ _ ≫ ι R) * (snd _ _ ≫ derivativeAlong τ u f) :=
  uncurry_fst_comp_map_eq f

/-- The derivative along `τ` is the unique `g` with `f (y d) = f (y 0_D) + d * g`. -/
example (f : U ⟶ R) (g : pullback ((ihom (firstOrderInfinitesimals R)).map u) τ ⟶ R)
    (h : uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) τ ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint τ u ≫ f) + (fst _ _ ≫ ι R) * (snd _ _ ≫ g)) :
    derivativeAlong τ u f = g :=
  derivativeAlong_eq h

/-- The sum, product and constant rules along `τ`: for `f * f + r`, the derivative is
`2 f (y 0_D) ∂f`. -/
example (f : U ⟶ R) (r : 𝟙_ C ⟶ R) :
    derivativeAlong τ u (f * f + toUnit U ≫ r) =
      (basePoint τ u ≫ f) * derivativeAlong τ u f +
        (basePoint τ u ≫ f) * derivativeAlong τ u f := by
  rw [derivativeAlong_add, derivativeAlong_mul, derivativeAlong_toUnit_comp, add_zero, mul_comm]

end Along

section Subobject

variable [HasPullbacks C] {U : C} (u : U ⟶ R)

example : basePoint (transposeTranslate (𝟙 R)) u ≫ u = pullback.snd _ _ :=
  basePoint_transposeTranslate_comp

/-- The path of a point `x` of `U_D` lies over `d ↦ x + d`. -/
example :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u)
      (transposeTranslate (𝟙 R)) ≫ (ihom _).map u) =
      snd _ _ ≫ pullback.snd _ _ + fst _ _ ≫ ι R :=
  uncurry_fst_comp_map_self

example (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u)
      (transposeTranslate (𝟙 R)) ≫ (ihom _).map f) =
      snd _ _ ≫ (basePoint (transposeTranslate (𝟙 R)) u ≫ f) +
        (fst _ _ ≫ ι R) * (snd _ _ ≫ derivativeOn u f) :=
  uncurry_fst_comp_map_eq_derivativeOn f

example (f : U ⟶ R) : derivativeOn u f = derivativeAlong (transposeTranslate (𝟙 R)) u f :=
  rfl

variable [Mono u] [IsInvariantUnderInfinitesimals u]

example : transposeTranslate u ≫ (ihom (firstOrderInfinitesimals R)).map u =
    u ≫ transposeTranslate (𝟙 R) :=
  transposeTranslate_comp_map u

example : toPullbackTransposeTranslate u ≫ basePoint (transposeTranslate (𝟙 R)) u = 𝟙 U :=
  toPullbackTransposeTranslate_comp_basePoint u

/-- On an invariant subobject, the derivative on `U_D` restricts to the derivative on `U`; on the
line, at `x ↦ x * x`, both are `x ↦ x + x`. -/
example (f : U ⟶ R) : toPullbackTransposeTranslate u ≫ derivativeOn u f = derivative u f :=
  toPullbackTransposeTranslate_comp_derivativeOn u f

example : toPullbackTransposeTranslate (𝟙 R) ≫ derivativeOn (𝟙 R) (𝟙 R * 𝟙 R) = 𝟙 R + 𝟙 R := by
  rw [toPullbackTransposeTranslate_comp_derivativeOn, derivative_mul, derivative_id, one_mul,
    mul_one]

/-- For an invariant subobject, `U_D ≅ U`, with inverse `x ↦ (d ↦ x + d, x)`. -/
example : (pullbackTransposeTranslateIso u).hom = basePoint (transposeTranslate (𝟙 R)) u :=
  rfl

example : (pullbackTransposeTranslateIso u).inv ≫ pullback.snd _ _ = u := by
  rw [pullbackTransposeTranslateIso_inv, toPullbackTransposeTranslate, pullback.lift_snd]

example : (pullbackTransposeTranslateIso u).hom ≫ (pullbackTransposeTranslateIso u).inv = 𝟙 _ :=
  (pullbackTransposeTranslateIso u).hom_inv_id

end Subobject

section Partial

variable [HasPullbacks C] [HasProduct fun _ : Fin 2 => R]

/-- The translation in the direction `0` moves the coordinate `0` and fixes the coordinate `1`. -/
example : coordinateTranslate (R := R) 0 ≫ Pi.π _ 0 =
    fst (∏ᶜ fun _ : Fin 2 => R) (firstOrderInfinitesimals R) ≫ Pi.π (fun _ : Fin 2 => R) 0 +
      snd (∏ᶜ fun _ : Fin 2 => R) (firstOrderInfinitesimals R) ≫ ι R := by
  rw [coordinateTranslate_π]
  simp

example : coordinateTranslate (R := R) 0 ≫ Pi.π _ 1 =
    fst (∏ᶜ fun _ : Fin 2 => R) (firstOrderInfinitesimals R) ≫ Pi.π (fun _ : Fin 2 => R) 1 := by
  rw [coordinateTranslate_π]
  simp

example (i : Fin 2) : coordinatePath (R := R) i ≫ evalAt (zero R) _ = 𝟙 _ :=
  coordinatePath_comp_evalAt i

example (i : Fin 2) :
    uncurry (coordinatePath (R := R) i) =
      (β_ (firstOrderInfinitesimals R) _).hom ≫ coordinateTranslate i :=
  uncurry_coordinatePath i

variable {U : C} (u : U ⟶ ∏ᶜ fun _ : Fin 2 => R)

example (i : Fin 2) : basePoint (coordinatePath i) u ≫ u = pullback.snd _ _ :=
  basePoint_coordinatePath_comp

example (i : Fin 2) (f : U ⟶ R) :
    uncurry (pullback.fst ((ihom (firstOrderInfinitesimals R)).map u) (coordinatePath i) ≫
      (ihom _).map f) =
      snd _ _ ≫ (basePoint (coordinatePath i) u ≫ f) +
        (fst _ _ ≫ ι R) * (snd _ _ ≫ partialDerivative i u f) :=
  uncurry_fst_comp_map_eq_partialDerivative f

/-- The `i`th partial derivative of the coordinate `π₀` on `R²` is `1` for `i = 0` and `0` for
`i = 1`: `(x + d e_i)₀ = x₀ + d` or `x₀`. -/
theorem partialDerivative_π (i : Fin 2) :
    partialDerivative i (𝟙 (∏ᶜ fun _ : Fin 2 => R)) (Pi.π (fun _ : Fin 2 => R) 0) =
      if (0 : Fin 2) = i then 1 else 0 := by
  apply partialDerivative_eq
  have h := uncurry_fst_comp_map_π (R := R) (i := i) (u := 𝟙 (∏ᶜ fun _ : Fin 2 => R)) 0
  rw [← uncurry_natural_right, Category.assoc, ← Functor.map_comp, Category.id_comp] at h
  have hb : basePoint (coordinatePath i) (𝟙 (∏ᶜ fun _ : Fin 2 => R)) = pullback.snd _ _ := by
    simpa using basePoint_coordinatePath_comp (u := 𝟙 (∏ᶜ fun _ : Fin 2 => R)) (i := i)
  rw [h, hb]
  split_ifs <;> simp

example : partialDerivative 0 (𝟙 (∏ᶜ fun _ : Fin 2 => R)) (Pi.π (fun _ : Fin 2 => R) 0) = 1 := by
  rw [partialDerivative_π]
  simp

example : partialDerivative 1 (𝟙 (∏ᶜ fun _ : Fin 2 => R)) (Pi.π (fun _ : Fin 2 => R) 0) = 0 := by
  rw [partialDerivative_π]
  simp

/-- The partial derivatives of `π₀ * π₀` on `R²`: `∂₀ (π₀²) = 2 x₀` and `∂₁ (π₀²) = 0`, by the
product rule along `x ↦ (d ↦ x + d e_i)`. -/
example :
    partialDerivative 0 (𝟙 (∏ᶜ fun _ : Fin 2 => R))
        (Pi.π (fun _ : Fin 2 => R) 0 * Pi.π (fun _ : Fin 2 => R) 0) =
      pullback.snd _ _ ≫ (Pi.π (fun _ : Fin 2 => R) 0 + Pi.π (fun _ : Fin 2 => R) 0) := by
  have hb : basePoint (coordinatePath 0) (𝟙 (∏ᶜ fun _ : Fin 2 => R)) = pullback.snd _ _ := by
    simpa using basePoint_coordinatePath_comp (u := 𝟙 (∏ᶜ fun _ : Fin 2 => R)) (i := 0)
  rw [partialDerivative, derivativeAlong_mul, ← partialDerivative, partialDerivative_π, hb,
    AddMonObj.comp_add]
  simp

example :
    partialDerivative 1 (𝟙 (∏ᶜ fun _ : Fin 2 => R))
        (Pi.π (fun _ : Fin 2 => R) 0 * Pi.π (fun _ : Fin 2 => R) 0) = 0 := by
  rw [partialDerivative, derivativeAlong_mul, ← partialDerivative, partialDerivative_π]
  simp

end Partial

end DerivativeAlongPathsTest

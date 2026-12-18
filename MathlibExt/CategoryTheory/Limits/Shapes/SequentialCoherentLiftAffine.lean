/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialProjectiveLimitLifting
public meta import Mathlib.Tactic.Abel

/-!
# Affine coordinates on coherent middle-limit lifts

For a fixed quotient input and one actual coherent lift \(y_0\), all other
lifts are uniquely \(y_0+a\lim(f)\), with \(a:U\to\lim S_1\). The inverse
coordinate is obtained from the existing exact limit row and its monic first
map. No projectivity of the test object is needed.

Differences satisfy an additive cocycle and transport through the original
short-complex maps and precomposition of test objects.

Source: derived here.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe uC vC

namespace CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Abelian C] [HasCountableProducts C]
  [HasExactLimitsOfShape (Discrete ℕ) C] [HasLimitsOfShape ℕᵒᵖ C]

/-- **Difference coordinate of two actual lifts.** For \(S,h\), a fixed
\(x:U\to\lim S_3\), and actual lifts \(y,y_0\), their difference factors
uniquely through \(\lim(f)\). This is the existing exact limit row.

Source: derived here. -/
def sequentialCoherentLiftDifference (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y y₀ : SequentialCoherentLift S x) : U ⟶ limit S.X₁ := by
  let hS := sequentialShortExact_of_objectwiseSplitting S h
  letI : Mono (limMap S.f) := sequentialLimitMap_f_mono S hS
  exact (sequentialLimitRow_exact S hS).lift (y.val - y₀.val)
    (by rw [Preadditive.sub_comp, y.property, y₀.property, sub_self])

/-- **Readout of the difference coordinate.** For the same actual
\(S,h,x,y,y_0\), the coordinate followed by \(\lim(f)\) is \(y-y_0\).

Source: derived here. -/
@[reassoc]
theorem sequentialCoherentLiftDifference_f (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y y₀ : SequentialCoherentLift S x) :
    sequentialCoherentLiftDifference S h x y y₀ ≫ limMap S.f = y.val - y₀.val := by
  let hS := sequentialShortExact_of_objectwiseSplitting S h
  letI : Mono (limMap S.f) := sequentialLimitMap_f_mono S hS
  exact (sequentialLimitRow_exact S hS).lift_f _ _

/-- **Translation by a left-limit map.** For a fixed coherent lift
\(y_0\) of \(x\), adding \(a\lim(f)\), with arbitrary
\(a:U\to\lim S_1\), gives another actual coherent lift of the same \(x\).

Source: derived here. -/
def sequentialCoherentLiftTranslate (S : ShortComplex (ℕᵒᵖ ⥤ C))
    {U : C} (x : U ⟶ limit S.X₃) (y₀ : SequentialCoherentLift S x)
    (a : U ⟶ limit S.X₁) : SequentialCoherentLift S x := by
  have hfg : limMap S.f ≫ limMap S.g = 0 := (sequentialLimitRow S).zero
  exact ⟨y₀.val + a ≫ limMap S.f, by
    rw [Preadditive.add_comp, Category.assoc, hfg, comp_zero, add_zero, y₀.property]⟩

/-- **Recovery of a translation coordinate.** For \(S,h,x,y_0,a\), the
difference between the translated lift and \(y_0\) is exactly \(a\).
The test object is arbitrary.

Source: derived here. -/
@[simp]
theorem sequentialCoherentLiftDifference_translate (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y₀ : SequentialCoherentLift S x) (a : U ⟶ limit S.X₁) :
    sequentialCoherentLiftDifference S h x (sequentialCoherentLiftTranslate S x y₀ a) y₀ = a := by
  letI : Mono (limMap S.f) :=
    sequentialLimitMap_f_mono S (sequentialShortExact_of_objectwiseSplitting S h)
  apply (cancel_mono (limMap S.f)).mp
  rw [sequentialCoherentLiftDifference_f]
  change (y₀.val + a ≫ limMap S.f) - y₀.val = a ≫ limMap S.f
  abel

/-- **Recovery of the original lift.** For the same \(S,h,x\), translating
\(y_0\) by the difference coordinate of \(y\) recovers \(y\), with its
original underlying map to the actual middle limit.

Source: derived here. -/
@[simp]
theorem sequentialCoherentLiftTranslate_difference (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y y₀ : SequentialCoherentLift S x) :
    sequentialCoherentLiftTranslate S x y₀ (sequentialCoherentLiftDifference S h x y y₀) = y := by
  apply Subtype.ext
  change y₀.val + sequentialCoherentLiftDifference S h x y y₀ ≫ limMap S.f = y.val
  rw [sequentialCoherentLiftDifference_f]
  abel

/-- **Affine coordinates for all coherent lifts.** Given one actual
lift \(y_0\), the maps \(a:U\to\lim S_1\) are in bijection with all coherent
lifts of \(x\), by \(a\mapsto y_0+a\lim(f)\). No projectivity is assumed.

Source: derived here. -/
def sequentialCoherentLiftAffineEquiv (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y₀ : SequentialCoherentLift S x) : (U ⟶ limit S.X₁) ≃ SequentialCoherentLift S x where
  toFun := sequentialCoherentLiftTranslate S x y₀
  invFun y := sequentialCoherentLiftDifference S h x y y₀
  left_inv := sequentialCoherentLiftDifference_translate S h x y₀
  right_inv y := sequentialCoherentLiftTranslate_difference S h x y y₀

/-- **Additive cocycle of lift differences.** For three actual lifts of
one \(x\), the coordinate from \(y_0\) to \(y_2\) is the sum of the
coordinates from \(y_0\) to \(y_1\) and from \(y_1\) to \(y_2\).

Source: derived here. -/
theorem sequentialCoherentLiftDifference_cocycle (S : ShortComplex (ℕᵒᵖ ⥤ C))
    (h : SequentialObjectwiseSplitting S) {U : C} (x : U ⟶ limit S.X₃)
    (y₀ y₁ y₂ : SequentialCoherentLift S x) :
    sequentialCoherentLiftDifference S h x y₂ y₀ =
      sequentialCoherentLiftDifference S h x y₂ y₁ +
        sequentialCoherentLiftDifference S h x y₁ y₀ := by
  letI : Mono (limMap S.f) :=
    sequentialLimitMap_f_mono S (sequentialShortExact_of_objectwiseSplitting S h)
  apply (cancel_mono (limMap S.f)).mp
  rw [Preadditive.add_comp, sequentialCoherentLiftDifference_f,
    sequentialCoherentLiftDifference_f, sequentialCoherentLiftDifference_f]
  abel

/-- **Naturality of difference coordinates.** For an actual
\(\mu:S\to S'\), transport of two coherent lifts carries their difference
through \(\lim(\mu_1)\). The target splitting is arbitrary and supplies its
own exact-row description.

Source: derived here. -/
theorem sequentialCoherentLiftDifference_naturality
    {S S' : ShortComplex (ℕᵒᵖ ⥤ C)} (μ : S ⟶ S')
    (h : SequentialObjectwiseSplitting S) (h' : SequentialObjectwiseSplitting S')
    {U : C} (x : U ⟶ limit S.X₃) (y y₀ : SequentialCoherentLift S x) :
    sequentialCoherentLiftDifference S h x y y₀ ≫ limMap μ.τ₁ =
      sequentialCoherentLiftDifference S' h' (x ≫ limMap μ.τ₃)
        (sequentialCoherentLiftMap μ x y) (sequentialCoherentLiftMap μ x y₀) := by
  have hf : limMap μ.τ₁ ≫ limMap S'.f = limMap S.f ≫ limMap μ.τ₂ := by
    change (lim (J := ℕᵒᵖ) (C := C)).map μ.τ₁ ≫ _ = _
    rw [← Functor.map_comp, ← Functor.map_comp, μ.comm₁₂]
  letI : Mono (limMap S'.f) :=
    sequentialLimitMap_f_mono S' (sequentialShortExact_of_objectwiseSplitting S' h')
  apply (cancel_mono (limMap S'.f)).mp
  rw [Category.assoc, hf, ← Category.assoc, sequentialCoherentLiftDifference_f,
    sequentialCoherentLiftDifference_f, Preadditive.sub_comp]
  rfl

/-- **Precomposition of difference coordinates.** For \(u:V\to U\),
the difference coordinate of the two precomposed lifts is \(u\) followed
by the original difference map. This uses the same actual sequence and limits.

Source: derived here. -/
theorem sequentialCoherentLiftDifference_precompose
    (S : ShortComplex (ℕᵒᵖ ⥤ C)) (h : SequentialObjectwiseSplitting S)
    {U V : C} (u : V ⟶ U) (x : U ⟶ limit S.X₃) (y y₀ : SequentialCoherentLift S x) :
    sequentialCoherentLiftDifference S h (u ≫ x)
      (sequentialCoherentLiftPrecompose S u x y)
      (sequentialCoherentLiftPrecompose S u x y₀) =
      u ≫ sequentialCoherentLiftDifference S h x y y₀ := by
  letI : Mono (limMap S.f) :=
    sequentialLimitMap_f_mono S (sequentialShortExact_of_objectwiseSplitting S h)
  apply (cancel_mono (limMap S.f)).mp
  rw [sequentialCoherentLiftDifference_f, Category.assoc,
    sequentialCoherentLiftDifference_f, Preadditive.comp_sub]
  rfl

end CategoryTheory.Limits

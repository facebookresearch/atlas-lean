/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.OfFunctorialResolutions
public import MathlibExt.CategoryTheory.Functor.Derived.ComparisonAlongResolution

/-!
# Actual functorial replacements earn right-derived comparisons

A fully faithful inclusion $U:A\to C$ and actual functorial replacements
$r:C\to A$, $i:\operatorname{id}_C\to U\circ r$ in the inverted morphism class
earn a native right-derivability structure. If the coefficient functor inverts
the original weak equivalences between representatives, the canonical native
derived unit and the actual replacement map compute the derived value.

Source: derived here from the native functorial-resolution construction.
-/

@[expose] public noncomputable section

universe uA vA uC vC uD vD uH vH

namespace CategoryTheory.Functor

variable {A : Type uA} [Category.{vA} A] {C : Type uC} [Category.{vC} C]
  {D : Type uD} [Category.{vD} D] {H : Type uH} [Category.{vH} H]
  {W₁ : MorphismProperty A} {W₂ : MorphismProperty C}
  (Φ : LocalizerMorphism W₁ W₂) [Φ.functor.Full] [Φ.functor.Faithful]
  [W₂.HasTwoOutOfThreeProperty] [W₂.IsMultiplicative]
  (ρ : C ⥤ A) (ι : 𝟭 C ⟶ ρ ⋙ Φ.functor)
  (hι : ∀ X : C, W₂ (ι.app X)) (hW : W₁ = W₂.inverseImage Φ.functor)

include ρ ι hι hW in
/-- **Actual functorial replacements give the native right-derivability structure.**
Let $A,C$ be categories, $W_1,W_2$ morphism properties and $U=\Phi$ an actual
fully faithful localizer morphism with $W_1=U^{-1}W_2$. Assume $W_2$ is
multiplicative and has two out of three. For an actual functor $r:C\to A$ and
natural transformation $i:\operatorname{id}_C\to U\circ r$ with every $i_X\in W_2$,
the native inclusion $U$ is a right-derivability structure.

Source: native functorial right resolutions, with the displayed actual maps. -/
theorem rightDerivability_of_actualFunctorialResolutions :
    Φ.IsRightDerivabilityStructure :=
  Φ.isRightDerivabilityStructure_of_functorial_resolutions ι hι hW

/-- **The actual functorial replacement computes the native right-derived value.**
Let $A,C,D,H$, $W_1,W_2$, $U=\Phi$, $r$ and $i$ have the displayed meanings:
$U$ is fully faithful, $W_1=U^{-1}W_2$, $W_2$ is multiplicative with two out of
three, and all actual $i_X:X\to U(rX)$ belong to $W_2$. Let $L:C\to D$ localize
$W_2$ and $T:C\to H$ invert $W_1$ on the representative category through $U$.
For every $X$, the canonical comparison
$T(U(rX))\to RT(LX)$ is an isomorphism, using the actual native unit followed
by $RT(L(i_X)^{-1})$. No unit or comparison isomorphism is an input.

Source: derived here from earned right derivability and the original replacement map. -/
theorem isIso_totalRightDerivedComparison_of_actualFunctorialResolution
    (T : C ⥤ H) (L : C ⥤ D) [L.IsLocalization W₂] (hT : Φ.Derives T) (X : C) :
    letI : Φ.IsRightDerivabilityStructure :=
      rightDerivability_of_actualFunctorialResolutions Φ ρ ι hι hW
    letI : T.HasPointwiseRightDerivedFunctor W₂ := hT.hasPointwiseRightDerivedFunctor
    letI : T.HasRightDerivedFunctor W₂ :=
      T.hasRightDerivedFunctor_of_hasPointwiseRightDerivedFunctor W₂
    IsIso (totalRightDerivedResolutionComparison T L W₂ (ι.app X) (hι X)) := by
  letI : Φ.IsRightDerivabilityStructure :=
    rightDerivability_of_actualFunctorialResolutions Φ ρ ι hι hW
  exact isIso_totalRightDerivedResolutionComparison_of_rightDerivability
    Φ T L hT (ρ.obj X) (ι.app X) (hι X)

end CategoryTheory.Functor

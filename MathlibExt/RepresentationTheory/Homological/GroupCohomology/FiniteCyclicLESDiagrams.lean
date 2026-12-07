/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientLES

/-!
# Actual diagrams of the cyclic coefficient long exact sequence

The coefficient quotient functors and earned connecting naturality give
maps of every repeating LES short complex. Their components are the original
induced coefficient maps; no invertibility of a diagram component is required.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X Y : ShortComplex (Rep k G)} (F : X ⟶ Y)

lemma oddQuotientSquare₁ :
    oddCoefficientQuotientMap g X.f ≫ oddCoefficientQuotientMap g F.τ₂ =
      oddCoefficientQuotientMap g F.τ₁ ≫ oddCoefficientQuotientMap g Y.f := by
  simpa only [Functor.map_comp] using (oddCoefficientQuotientFunctor (k := k) g).congr_map F.comm₁₂

lemma oddQuotientSquare₂ :
    oddCoefficientQuotientMap g X.g ≫ oddCoefficientQuotientMap g F.τ₃ =
      oddCoefficientQuotientMap g F.τ₂ ≫ oddCoefficientQuotientMap g Y.g := by
  simpa only [Functor.map_comp] using (oddCoefficientQuotientFunctor (k := k) g).congr_map F.comm₂₃

lemma evenQuotientSquare₁ :
    evenCoefficientQuotientMap g X.f ≫ evenCoefficientQuotientMap g F.τ₂ =
      evenCoefficientQuotientMap g F.τ₁ ≫ evenCoefficientQuotientMap g Y.f := by
  simpa only [Functor.map_comp] using (evenCoefficientQuotientFunctor (k := k) g).congr_map F.comm₁₂

lemma evenQuotientSquare₂ :
    evenCoefficientQuotientMap g X.g ≫ evenCoefficientQuotientMap g F.τ₃ =
      evenCoefficientQuotientMap g F.τ₂ ≫ evenCoefficientQuotientMap g Y.g := by
  simpa only [Functor.map_comp] using (evenCoefficientQuotientFunctor (k := k) g).congr_map F.comm₂₃

def normConnectingLeftDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    normConnectingLeftSequence g hg hX ⟶ normConnectingLeftSequence g hg hY where
  τ₁ := oddCoefficientQuotientMap g F.τ₃
  τ₂ := evenCoefficientQuotientMap g F.τ₁
  τ₃ := evenCoefficientQuotientMap g F.τ₂
  comm₁₂ := oddEvenConnectingQuotientMap_naturality g hg F hX hY 1 (by decide)
  comm₂₃ := by simpa only [normConnectingLeftSequence_g] using evenQuotientSquare₁ g F

def normConnectingRightDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    normConnectingRightSequence g hg hX ⟶ normConnectingRightSequence g hg hY where
  τ₁ := oddCoefficientQuotientMap g F.τ₂
  τ₂ := oddCoefficientQuotientMap g F.τ₃
  τ₃ := evenCoefficientQuotientMap g F.τ₁
  comm₁₂ := by simpa only [normConnectingRightSequence_f] using oddQuotientSquare₂ g F
  comm₂₃ := oddEvenConnectingQuotientMap_naturality g hg F hX hY 1 (by decide)

def differenceConnectingLeftDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    differenceConnectingLeftSequence g hg hX ⟶ differenceConnectingLeftSequence g hg hY where
  τ₁ := evenCoefficientQuotientMap g F.τ₃
  τ₂ := oddCoefficientQuotientMap g F.τ₁
  τ₃ := oddCoefficientQuotientMap g F.τ₂
  comm₁₂ := evenOddConnectingQuotientMap_naturality g hg F hX hY 2 (by decide)
  comm₂₃ := by simpa only [differenceConnectingLeftSequence_g] using oddQuotientSquare₁ g F

def differenceConnectingRightDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    differenceConnectingRightSequence g hg hX ⟶ differenceConnectingRightSequence g hg hY where
  τ₁ := evenCoefficientQuotientMap g F.τ₂
  τ₂ := evenCoefficientQuotientMap g F.τ₃
  τ₃ := oddCoefficientQuotientMap g F.τ₁
  comm₁₂ := by simpa only [differenceConnectingRightSequence_f] using evenQuotientSquare₂ g F
  comm₂₃ := evenOddConnectingQuotientMap_naturality g hg F hX hY 2 (by decide)

def oddCoefficientMiddleDiagram : oddCoefficientMiddleSequence g hg X ⟶ oddCoefficientMiddleSequence g hg Y where
  τ₁ := oddCoefficientQuotientMap g F.τ₁
  τ₂ := oddCoefficientQuotientMap g F.τ₂
  τ₃ := oddCoefficientQuotientMap g F.τ₃
  comm₁₂ := by simpa only [oddCoefficientMiddleSequence_f] using oddQuotientSquare₁ g F
  comm₂₃ := by simpa only [oddCoefficientMiddleSequence_g] using oddQuotientSquare₂ g F

def evenCoefficientMiddleDiagram : evenCoefficientMiddleSequence g hg X ⟶ evenCoefficientMiddleSequence g hg Y where
  τ₁ := evenCoefficientQuotientMap g F.τ₁
  τ₂ := evenCoefficientQuotientMap g F.τ₂
  τ₃ := evenCoefficientQuotientMap g F.τ₃
  comm₁₂ := by simpa only [evenCoefficientMiddleSequence_f] using evenQuotientSquare₁ g F
  comm₂₃ := by simpa only [evenCoefficientMiddleSequence_g] using evenQuotientSquare₂ g F

end Rep.FiniteCyclicGroup

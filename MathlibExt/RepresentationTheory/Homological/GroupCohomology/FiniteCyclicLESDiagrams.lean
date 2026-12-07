/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicCoefficientLES

/-!
# Naturality of the positive cyclic coefficient long exact sequence

A diagram of short exact coefficient sequences induces maps at all six
positions of the repeating positive sequence. Functoriality gives the
squares between coefficient quotient maps, and connecting naturality gives
the remaining squares. The components are the maps induced by the original
coefficient diagram, including diagrams with noninvertible components.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X Y : ShortComplex (Rep k G)} (F : X ⟶ Y)

/-- A coefficient diagram commutes with the first odd quotient map. -/
lemma oddQuotientSquare₁ :
    oddCoefficientQuotientMap g X.f ≫ oddCoefficientQuotientMap g F.τ₂ =
      oddCoefficientQuotientMap g F.τ₁ ≫ oddCoefficientQuotientMap g Y.f := by
  simpa only [Functor.map_comp] using (oddCoefficientQuotientFunctor (k := k) g).congr_map F.comm₁₂

/-- A coefficient diagram commutes with the second odd quotient map. -/
lemma oddQuotientSquare₂ :
    oddCoefficientQuotientMap g X.g ≫ oddCoefficientQuotientMap g F.τ₃ =
      oddCoefficientQuotientMap g F.τ₂ ≫ oddCoefficientQuotientMap g Y.g := by
  simpa only [Functor.map_comp] using (oddCoefficientQuotientFunctor (k := k) g).congr_map F.comm₂₃

/-- A coefficient diagram commutes with the first even quotient map. -/
lemma evenQuotientSquare₁ :
    evenCoefficientQuotientMap g X.f ≫ evenCoefficientQuotientMap g F.τ₂ =
      evenCoefficientQuotientMap g F.τ₁ ≫ evenCoefficientQuotientMap g Y.f := by
  simpa only [Functor.map_comp] using (evenCoefficientQuotientFunctor (k := k) g).congr_map F.comm₁₂

/-- A coefficient diagram commutes with the second even quotient map. -/
lemma evenQuotientSquare₂ :
    evenCoefficientQuotientMap g X.g ≫ evenCoefficientQuotientMap g F.τ₃ =
      evenCoefficientQuotientMap g F.τ₂ ≫ evenCoefficientQuotientMap g Y.g := by
  simpa only [Functor.map_comp] using (evenCoefficientQuotientFunctor (k := k) g).congr_map F.comm₂₃

/-- The induced diagram on the norm connecting map and following coefficient map. -/
def normConnectingLeftDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    normConnectingLeftSequence g hg hX ⟶ normConnectingLeftSequence g hg hY where
  τ₁ := oddCoefficientQuotientMap g F.τ₃
  τ₂ := evenCoefficientQuotientMap g F.τ₁
  τ₃ := evenCoefficientQuotientMap g F.τ₂
  comm₁₂ := oddEvenConnectingQuotientMap_naturality g hg F hX hY 1 (by decide)
  comm₂₃ := by simpa only [normConnectingLeftSequence_g] using evenQuotientSquare₁ g F

/-- The induced diagram on the coefficient map preceding the norm connecting map. -/
def normConnectingRightDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    normConnectingRightSequence g hg hX ⟶ normConnectingRightSequence g hg hY where
  τ₁ := oddCoefficientQuotientMap g F.τ₂
  τ₂ := oddCoefficientQuotientMap g F.τ₃
  τ₃ := evenCoefficientQuotientMap g F.τ₁
  comm₁₂ := by simpa only [normConnectingRightSequence_f] using oddQuotientSquare₂ g F
  comm₂₃ := oddEvenConnectingQuotientMap_naturality g hg F hX hY 1 (by decide)

/-- The induced diagram on the difference connecting map and following coefficient map. -/
def differenceConnectingLeftDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    differenceConnectingLeftSequence g hg hX ⟶ differenceConnectingLeftSequence g hg hY where
  τ₁ := evenCoefficientQuotientMap g F.τ₃
  τ₂ := oddCoefficientQuotientMap g F.τ₁
  τ₃ := oddCoefficientQuotientMap g F.τ₂
  comm₁₂ := evenOddConnectingQuotientMap_naturality g hg F hX hY 2 (by decide)
  comm₂₃ := by simpa only [differenceConnectingLeftSequence_g] using oddQuotientSquare₁ g F

/-- The induced diagram on the coefficient map preceding the difference connecting map. -/
def differenceConnectingRightDiagram (hX : X.ShortExact) (hY : Y.ShortExact) :
    differenceConnectingRightSequence g hg hX ⟶ differenceConnectingRightSequence g hg hY where
  τ₁ := evenCoefficientQuotientMap g F.τ₂
  τ₂ := evenCoefficientQuotientMap g F.τ₃
  τ₃ := oddCoefficientQuotientMap g F.τ₁
  comm₁₂ := by simpa only [differenceConnectingRightSequence_f] using evenQuotientSquare₂ g F
  comm₂₃ := evenOddConnectingQuotientMap_naturality g hg F hX hY 2 (by decide)

/-- The induced diagram of the two odd coefficient quotient maps. -/
def oddCoefficientMiddleDiagram : oddCoefficientMiddleSequence g hg X ⟶ oddCoefficientMiddleSequence g hg Y where
  τ₁ := oddCoefficientQuotientMap g F.τ₁
  τ₂ := oddCoefficientQuotientMap g F.τ₂
  τ₃ := oddCoefficientQuotientMap g F.τ₃
  comm₁₂ := by simpa only [oddCoefficientMiddleSequence_f] using oddQuotientSquare₁ g F
  comm₂₃ := by simpa only [oddCoefficientMiddleSequence_g] using oddQuotientSquare₂ g F

/-- The induced diagram of the two positive even coefficient quotient maps. -/
def evenCoefficientMiddleDiagram : evenCoefficientMiddleSequence g hg X ⟶ evenCoefficientMiddleSequence g hg Y where
  τ₁ := evenCoefficientQuotientMap g F.τ₁
  τ₂ := evenCoefficientQuotientMap g F.τ₂
  τ₃ := evenCoefficientQuotientMap g F.τ₃
  comm₁₂ := by simpa only [evenCoefficientMiddleSequence_f] using evenQuotientSquare₁ g F
  comm₂₃ := by simpa only [evenCoefficientMiddleSequence_g] using evenQuotientSquare₂ g F

end Rep.FiniteCyclicGroup

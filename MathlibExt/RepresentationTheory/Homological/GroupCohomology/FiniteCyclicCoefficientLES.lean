/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.ShortComplex.TransportSequence
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteCyclicConnectingQuotients

/-!
# The positive cyclic coefficient long exact sequence

For a short exact sequence A → B → C, the positive part repeats the six
quotient terms odd(A), odd(B), odd(C), even(A), even(B), even(C). The two
connecting arrows are the degree-independent norm and generator-difference
connecting maps. Transport from the group-cohomology long exact sequence
proves exactness at all six positions and identifies every other arrow with
the induced coefficient quotient map.
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace Rep.FiniteCyclicGroup

variable {k G : Type u} [CommRing k] [CommGroup G] [Fintype G]
variable (g : G) (hg : ∀ h, h ∈ Subgroup.zpowers g)
variable {X : ShortComplex (Rep k G)}

/-- The norm connecting map followed by the even coefficient injection map. -/
def normConnectingLeftSequence (hX : X.ShortExact) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₁ hX (i := 1) (j := 2) rfl)
    (oddCoefficientCohomologyIso g hg X.X₃ 1 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₁ 2 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₂ 2 (by decide))

/-- The odd coefficient quotient map followed by the norm connecting map. -/
def normConnectingRightSequence (hX : X.ShortExact) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₃ hX (i := 1) (j := 2) rfl)
    (oddCoefficientCohomologyIso g hg X.X₂ 1 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₃ 1 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₁ 2 (by decide))

/-- The difference connecting map followed by the odd coefficient injection map. -/
def differenceConnectingLeftSequence (hX : X.ShortExact) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₁ hX (i := 2) (j := 3) rfl)
    (evenCoefficientCohomologyIso g hg X.X₃ 2 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₁ 3 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₂ 3 (by decide))

/-- The even coefficient quotient map followed by the difference connecting map. -/
def differenceConnectingRightSequence (hX : X.ShortExact) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₃ hX (i := 2) (j := 3) rfl)
    (evenCoefficientCohomologyIso g hg X.X₂ 2 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₃ 2 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₁ 3 (by decide))

/-- The two induced coefficient maps on the odd quotients. -/
def oddCoefficientMiddleSequence (X : ShortComplex (Rep k G)) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₂ X 1)
    (oddCoefficientCohomologyIso g hg X.X₁ 1 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₂ 1 (by decide))
    (oddCoefficientCohomologyIso g hg X.X₃ 1 (by decide))

/-- The two induced coefficient maps on the positive even quotients. -/
def evenCoefficientMiddleSequence (X : ShortComplex (Rep k G)) : ShortComplex (ModuleCat k) :=
  ShortComplex.transportSequence (groupCohomology.mapShortComplex₂ X 2)
    (evenCoefficientCohomologyIso g hg X.X₁ 2 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₂ 2 (by decide))
    (evenCoefficientCohomologyIso g hg X.X₃ 2 (by decide))

@[simp]
lemma normConnectingLeftSequence_f (hX : X.ShortExact) :
    (normConnectingLeftSequence g hg hX).f = normCoefficientConnecting g hg hX := rfl

@[simp]
lemma normConnectingLeftSequence_g (hX : X.ShortExact) :
    (normConnectingLeftSequence g hg hX).g = evenCoefficientQuotientMap g X.f :=
  evenCoefficient_transportMap g hg X.f 2 (by decide)

@[simp]
lemma normConnectingRightSequence_f (hX : X.ShortExact) :
    (normConnectingRightSequence g hg hX).f = oddCoefficientQuotientMap g X.g :=
  oddCoefficient_transportMap g hg X.g 1 (by decide)

@[simp]
lemma normConnectingRightSequence_g (hX : X.ShortExact) :
    (normConnectingRightSequence g hg hX).g = normCoefficientConnecting g hg hX := rfl

@[simp]
lemma differenceConnectingLeftSequence_f (hX : X.ShortExact) :
    (differenceConnectingLeftSequence g hg hX).f = differenceCoefficientConnecting g hg hX := rfl

@[simp]
lemma differenceConnectingLeftSequence_g (hX : X.ShortExact) :
    (differenceConnectingLeftSequence g hg hX).g = oddCoefficientQuotientMap g X.f :=
  oddCoefficient_transportMap g hg X.f 3 (by decide)

@[simp]
lemma differenceConnectingRightSequence_f (hX : X.ShortExact) :
    (differenceConnectingRightSequence g hg hX).f = evenCoefficientQuotientMap g X.g :=
  evenCoefficient_transportMap g hg X.g 2 (by decide)

@[simp]
lemma differenceConnectingRightSequence_g (hX : X.ShortExact) :
    (differenceConnectingRightSequence g hg hX).g = differenceCoefficientConnecting g hg hX := rfl

@[simp]
lemma oddCoefficientMiddleSequence_f (X : ShortComplex (Rep k G)) :
    (oddCoefficientMiddleSequence g hg X).f = oddCoefficientQuotientMap g X.f :=
  oddCoefficient_transportMap g hg X.f 1 (by decide)

@[simp]
lemma oddCoefficientMiddleSequence_g (X : ShortComplex (Rep k G)) :
    (oddCoefficientMiddleSequence g hg X).g = oddCoefficientQuotientMap g X.g :=
  oddCoefficient_transportMap g hg X.g 1 (by decide)

@[simp]
lemma evenCoefficientMiddleSequence_f (X : ShortComplex (Rep k G)) :
    (evenCoefficientMiddleSequence g hg X).f = evenCoefficientQuotientMap g X.f :=
  evenCoefficient_transportMap g hg X.f 2 (by decide)

@[simp]
lemma evenCoefficientMiddleSequence_g (X : ShortComplex (Rep k G)) :
    (evenCoefficientMiddleSequence g hg X).g = evenCoefficientQuotientMap g X.g :=
  evenCoefficient_transportMap g hg X.g 2 (by decide)

/-- The repeating sequence is exact at the even quotient of the first coefficient. -/
lemma normConnectingLeftSequence_exact (hX : X.ShortExact) :
    (normConnectingLeftSequence g hg hX).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₁_exact hX rfl)

/-- The repeating sequence is exact at the odd quotient of the last coefficient. -/
lemma normConnectingRightSequence_exact (hX : X.ShortExact) :
    (normConnectingRightSequence g hg hX).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₃_exact hX rfl)

/-- The repeating sequence is exact at the odd quotient of the first coefficient. -/
lemma differenceConnectingLeftSequence_exact (hX : X.ShortExact) :
    (differenceConnectingLeftSequence g hg hX).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₁_exact hX rfl)

/-- The repeating sequence is exact at the even quotient of the last coefficient. -/
lemma differenceConnectingRightSequence_exact (hX : X.ShortExact) :
    (differenceConnectingRightSequence g hg hX).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₃_exact hX rfl)

/-- The repeating sequence is exact at the odd quotient of the middle coefficient. -/
lemma oddCoefficientMiddleSequence_exact (hX : X.ShortExact) :
    (oddCoefficientMiddleSequence g hg X).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₂_exact hX 1)

/-- The repeating sequence is exact at the even quotient of the middle coefficient. -/
lemma evenCoefficientMiddleSequence_exact (hX : X.ShortExact) :
    (evenCoefficientMiddleSequence g hg X).Exact :=
  ShortComplex.transportSequence_exact _ _ _ _ (groupCohomology.mapShortComplex₂_exact hX 2)

end Rep.FiniteCyclicGroup

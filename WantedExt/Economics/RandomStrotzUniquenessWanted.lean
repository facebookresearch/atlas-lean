/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Domains.Economics.Preference.Basic
public import Mathlib.Geometry.Convex.ConvexSpace.Topology
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

@[expose] public section

open Convexity MeasureTheory MathlibExt.Economics
open MathlibExt.Economics.ExpectedUtility

namespace WantedExt.Economics.RandomStrotzUniquenessWanted

abbrev Menu (Z : Type*) :=
  {x : Set (StdSimplex ℝ Z) // IsCompact x ∧ x.Nonempty}

def trivialUtilities (Z : Type*) : Set (Z → ℝ) :=
  {w | ∃ b : ℝ, w = fun _ => b}

noncomputable def bestValue {Z : Type*} [Fintype Z]
    (u w : Z → ℝ) (x : Menu Z) : ℝ :=
  sSup (expectedUtility u '' PreferenceRelation.choice
    (fun β α => expectedUtility w α ≤ expectedUtility w β) x.val)

noncomputable def randomStrotzValue {Z : Type*} [Fintype Z]
    (u : Z → ℝ) (μ : ProbabilityMeasure (Z → ℝ)) (x : Menu Z) : ℝ :=
  ∫ w, bestValue u w x ∂μ.toMeasure

def IsRandomStrotzRepresentation {Z : Type*} [Fintype Z]
    (P : Preference (Menu Z)) (u : Z → ℝ) (μ : ProbabilityMeasure (Z → ℝ)) : Prop :=
  u ∉ trivialUtilities Z ∧
    μ.toMeasure (trivialUtilities Z) = 0 ∧
    (∀ x : Menu Z, Integrable (fun w => bestValue u w x) μ.toMeasure) ∧
    ∀ x y : Menu Z, P.R x y ↔ randomStrotzValue u μ y ≤ randomStrotzValue u μ x

def ordinalSaturation {Z : Type*} (E : Set (Z → ℝ)) : Set (Z → ℝ) :=
  {w | ∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, (fun z => a * w z + b) ∈ E}

def OrdinallyEquivalent {Z : Type*}
    (μ μ' : ProbabilityMeasure (Z → ℝ)) : Prop :=
  ∀ E : Set (Z → ℝ), MeasurableSet E →
    μ.toMeasure (ordinalSaturation E) = μ'.toMeasure (ordinalSaturation E)

/-- **Random Strotz representations are unique up to ordinal equivalence.**
Let `Z` be a finite nonempty prize set, lotteries be `StdSimplex ℝ Z`, and
menus be its nonempty compact subsets. Expected utility is the existing
`expectedUtility w p = ∑ z, p.weights z * w z`, so utility vectors are
`Z → ℝ` with their Borel sigma-algebra. Trivial vectors are constant vectors.
For a menu `x`, `B_w(x)` consists of its `w`-maximizing lotteries, encoded by
`PreferenceRelation.choice`. The value `bestValue u w x` is
`max_{β ∈ B_w(x)} expectedUtility u β`, encoded as the supremum of those
values; compactness and continuity make this an attained finite maximum.
A random Strotz representation has nontrivial `u`, a probability measure
`μ` assigning zero mass to trivial vectors, and
`V_RS(x) = ∫ w, bestValue u w x ∂μ.toMeasure` representing `P`.
Integrability for every menu is explicit, so this is a finite expectation.
For Borel `E`, `ordinalSaturation E` is
`{w | ∃ a > 0, ∃ b, (fun z => a * w z + b) ∈ E}`. Measure application to
this saturation uses the Borel measure's outer-measure evaluation, also
agreeing with its completion on completed measurable sets.

If `P` has a strict comparison and `(u, μ)`, `(u', μ')` are random Strotz
representations of `P`, then `u' z = a * u z + b` for some `a > 0`, `b : ℝ`,
and `μ`, `μ'` agree on `ordinalSaturation E` for every Borel `E`.

Source: E. Dekel and B. L. Lipman, "Costly self-control and random
self-indulgence", Econometrica 80(3) (2012), 1271–1302,
https://doi.org/10.3982/ECTA9280, Section 4, definition of ordinal
equivalence and Theorem 3 (pp. 1282–1283), and Appendix (proof of Theorem 3);
Supplement (2012), Lemma 3 and Lemma S1. The source's `a ∈ ℝ₊` is read
as strictly positive. Nonemptiness of the prize set and integrability of
the displayed expectations are explicit conventions of the setting. -/
theorem_wanted randomStrotzRepresentations_unique
    (Z : Type*) [Fintype Z] [Nonempty Z]
    (P : Preference (Menu Z))
    (hstrict : ∃ x y : Menu Z, P.StrictPref x y)
    (u u' : Z → ℝ) (μ μ' : ProbabilityMeasure (Z → ℝ))
    (hrep : IsRandomStrotzRepresentation P u μ)
    (hrep' : IsRandomStrotzRepresentation P u' μ') :
    (∃ a : ℝ, 0 < a ∧ ∃ b : ℝ, u' = fun z => a * u z + b) ∧
      OrdinallyEquivalent μ μ'

end WantedExt.Economics.RandomStrotzUniquenessWanted

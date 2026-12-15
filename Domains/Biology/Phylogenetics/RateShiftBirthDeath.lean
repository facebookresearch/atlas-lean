/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# The branching construction of a birth–death process with regime shifts

Lineages carry a regime with speciation rate `birth i`, extinction rate `death i` and a background
shift rate `η` to a fresh regime drawn from a law `ν`. The process is built from independent
uniform noise attached to the vertices of a binary-heap enumeration (`Noise`, `noiseLaw`), resolved
by a depth-truncated recursion (`truncatedSample`) whose limit is the sampled genealogy
(`sampledGenealogy`). `E` is the probability that a lineage leaves no sampled descendant.

The definitions keep the names they had in the module of wanted statements that uses them.

## References

* [D. L. Rabosky, J. S. Mitchell and J. Chang, *Is BAMM flawed? Theoretical and practical concerns
  in the analysis of multi-rate diversification models* (section "Likelihoods of Rate-Shift
  Models", equations (1)–(2))](https://doi.org/10.1093/sysbio/syx037), Systematic Biology (2017).
-/

@[expose] public section

namespace WantedExt.Biology.RateShiftBirthDeathWanted

open MeasureTheory Set Filter
open scoped unitInterval Topology NNReal ENNReal

/-- Independent clock, event-choice and sampling uniforms, and a fresh regime, at each
vertex of the binary-heap enumeration rooted at `0`. -/
abbrev Noise (Regime : Type*) := ℕ → unitInterval × unitInterval × unitInterval × Regime

noncomputable def noiseLaw {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime) :
    Measure (Noise Regime) :=
  Measure.infinitePi fun _ : ℕ =>
    (volume : Measure unitInterval).prod
      ((volume : Measure unitInterval).prod ((volume : Measure unitInterval).prod ν))

/-- `none` is no sample; `some (b,H)` has `H.length + 1` sampled tips and consecutive
planar divergence ages `H`. The flag `b` records absence of shifts on the sampled genealogy;
shifts on branches with no sampled descendants do not affect it. -/
abbrev Sample := Option (Bool × List ℝ)

def joinSamples (a : ℝ) : Sample → Sample → Sample
  | none, r => r
  | l, none => l
  | some (b, l), some (c, r) => some (b && c, l ++ [a] ++ r)

def markShift : Sample → Sample
  | none => none
  | some (_, h) => some (false, h)

/-- Resolve at most `d` events down each ancestral path. The outer `none` is unresolved;
`some none` is a resolved empty sample. A zero total rate gives an infinite waiting time.
Birth replaces the lineage by two independent daughters, death removes it, and a shift
restarts it in the fresh regime. Extant tips are independently sampled with fraction `f`. -/
noncomputable def truncatedSample {Regime : Type*} (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (u : Noise Regime) : ℕ → ℕ → Regime → ℝ → Option Sample
  | 0, _, _, _ => none
  | d + 1, v, i, t =>
      let r : ℝ := birth i + death i + η
      let w := -Real.log (u v).1 / r
      if r = 0 ∨ t < w then
        some (if ((u v).2.2.1 : ℝ) < f then some (true, []) else none)
      else if ((u v).2.1 : ℝ) < (birth i : ℝ) / r then
        match truncatedSample birth death η f u d (2 * v + 1) i (t - w),
          truncatedSample birth death η f u d (2 * v + 2) i (t - w) with
        | some l, some r => some (joinSamples (t - w) l r)
        | _, _ => none
      else if ((u v).2.1 : ℝ) < ((birth i : ℝ) + death i) / r then some none
      else (truncatedSample birth death η f u d (2 * v + 1) (u v).2.2.2 (t - w)).map markShift

/-- The resolved sampled genealogy, with an empty default on unresolved noise.
`hfinite` in the wanted statement makes that default a null-set convention. -/
noncomputable def sampledGenealogy {Regime : Type*} (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (i : Regime) (t : ℝ) (u : Noise Regime) : Sample := by
  classical
  exact if h : ∃ g : Sample, ∃ d, truncatedSample birth death η f u d 0 i t = some g then
    h.choose else none

/-- Probability of no sampled descendant, evaluated from the genealogy law. -/
noncomputable def E {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) : ℝ :=
  (noiseLaw ν {u | sampledGenealogy birth death η f i t u = none}).toReal

end WantedExt.Biology.RateShiftBirthDeathWanted

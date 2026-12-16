/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic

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

/-- Probability of no sampled descendant for a lineage that starts in a fresh regime drawn
from the shift distribution `ν`. -/
noncomputable def Φ {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (f : unitInterval) (t : ℝ) (η : ℝ≥0) : ℝ :=
  ∫ j, E ν birth death η f j t ∂ν

/-- The law of the divergence-age vector of an `n + 1`-tip sample with no shift on its
observed genealogy. This is a subprobability measure; empty samples are excluded. -/
noncomputable def observedLaw {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval) (i : Regime) (t : ℝ) (n : ℕ) :
    Measure (Fin n → ℝ) :=
  Measure.map (fun u k =>
    ((sampledGenealogy birth death η f i t u).getD (false, [])).2.getD k.val 0)
    ((noiseLaw ν).restrict {u | ∃ h : List ℝ, h.length = n ∧
      sampledGenealogy birth death η f i t u = some (true, h)})

/-- A continuous nonnegative likelihood density of `observedLaw`: the law of the sampled
genealogy on samples with no shift on the observed genealogy. For zero divergence ages
(`n = 0`) this is the probability of a single sampled tip with no shift on its lineage. For positive `n`
it is a density with respect to the node ages, rather than the probability of an exact
continuous-time tree. Continuity includes the boundary where a root age equals `t`. -/
def IsLikelihood {Regime : Type*} [MeasurableSpace Regime] (ν : Measure Regime)
    (birth death : Regime → ℝ≥0) (η : ℝ≥0) (f : unitInterval)
    (D : Regime → ℝ → List ℝ → ℝ) : Prop :=
  (∀ i n, ContinuousOn (fun p : ℝ × (Fin n → ℝ) => D i p.1 (List.ofFn p.2))
    {p | 0 ≤ p.1 ∧ ∀ k, p.2 k ∈ Icc 0 p.1}) ∧
  (∀ i n t (x : Fin n → ℝ), 0 ≤ t → (∀ k, x k ∈ Icc 0 t) →
    0 ≤ D i t (List.ofFn x)) ∧
  (∀ i n t, 0 ≤ t → observedLaw ν birth death η f i t n =
    (volume.restrict {x : Fin n → ℝ | ∀ k, x k ∈ Ioo 0 t}).withDensity
      (fun x => ENNReal.ofReal (D i t (List.ofFn x))))

/-- **Backward equations for a birth–death process with regime shifts.** Rates are
nonnegative, fresh regimes have probability law `ν`, and present-day sampling is independent
with fraction `f`. `hfinite` expresses the nonexplosive, finite-horizon branching construction;
measurable rates and a continuous likelihood density specify the probabilistic meaning of
the source's observables. Regime space need not be finite, and neither rate must be positive.

Time is measured backward from the present. For any fixed observed planar descendant tree
with divergence ages `h`, `D i t h` is its likelihood with no shift on the observed genealogy.
Shifts in unsampled side branches are allowed and are integrated out through `E`. Its backward
equation holds above that tree's root, with a right derivative at the root. `E` is the
probability of no sampled descendant, and `Φ t η` averages it over a newly drawn regime.
At tips `E i 0 = 1 - f` and `D i 0 [] = f`. At an observed speciation of age `a`, the two
ordered daughter likelihoods multiply with the birth rate. With no shifts and complete
sampling, unequal birth and death rates give the stated negative-exponential extinction law.

Sources: D. L. Rabosky, J. S. Mitchell and J. Chang, "Is BAMM flawed? Theoretical and practical
concerns in the analysis of multi-rate diversification models", Systematic Biology (2017),
https://doi.org/10.1093/sysbio/syx037, section "Likelihoods of Rate-Shift Models", equations
(1)–(2); W. P. Maddison, P. E. Midford and S. P. Otto, "Estimating a binary
character's effect on speciation and extinction", Systematic Biology (2007). -/
public theorem_wanted backward_equations {Regime : Type*} [MeasurableSpace Regime]
    (ν : Measure Regime) [IsProbabilityMeasure ν] (birth death : Regime → ℝ≥0) (η : ℝ≥0)
    (f : unitInterval) (hbirth : Measurable birth) (hdeath : Measurable death)
    (hfinite : ∀ i t, 0 ≤ t → ∀ᵐ u ∂noiseLaw ν,
      ∃ d g, truncatedSample birth death η f u d 0 i t = some g)
    (D : Regime → ℝ → List ℝ → ℝ) (hD : IsLikelihood ν birth death η f D) :
    (∀ i (h : List ℝ) (a t : ℝ), 0 ≤ a → (∀ s ∈ h, s ∈ Icc 0 a) → a ≤ t →
      HasDerivWithinAt (fun s => D i s h)
        (-((birth i : ℝ) + death i + η) * D i t h +
          2 * birth i * D i t h * E ν birth death η f i t) (Ici a) t) ∧
    (∀ i t, 0 ≤ t → HasDerivWithinAt (E ν birth death η f i)
      ((death i : ℝ) - ((birth i : ℝ) + death i + η) * E ν birth death η f i t +
        birth i * E ν birth death η f i t ^ 2 + η * Φ ν birth death f t η) (Ici 0) t) ∧
    (∀ i, E ν birth death η f i 0 = 1 - (f : ℝ) ∧ D i 0 [] = (f : ℝ)) ∧
    (∀ i a (l r : List ℝ), 0 ≤ a → (∀ s ∈ l, s ∈ Icc 0 a) →
      (∀ s ∈ r, s ∈ Icc 0 a) → D i a (l ++ [a] ++ r) = birth i * D i a l * D i a r) ∧
    (η = 0 → (f : ℝ) = 1 → ∀ i t, 0 ≤ t → birth i ≠ death i →
      E ν birth death η f i t =
        (death i : ℝ) * (1 - Real.exp (-(((birth i : ℝ) - death i) * t))) /
          ((birth i : ℝ) - death i * Real.exp (-(((birth i : ℝ) - death i) * t))))

end WantedExt.Biology.RateShiftBirthDeathWanted

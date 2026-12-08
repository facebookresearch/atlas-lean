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
public import Mathlib.Probability.ConditionalProbability
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # Total-richness sufficiency for higher-level birth–death skyline phylogenies -/

@[expose] public section

namespace WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

open MeasureTheory ProbabilityTheory
open scoped unitInterval BigOperators

/-- Change times `t₀, …, tₖ` with a birth rate and a death rate for each interval; the last
interval ends at the stem age. -/
structure Skyline (k : ℕ) where
  times : Fin (k + 1) → ℝ
  birth : Fin (k + 1) → ℝ
  death : Fin (k + 1) → ℝ

/-- A finite skyline starting at the present, with arbitrary positive birth rates and
nonnegative death rates on its strictly ordered intervals, with all change times below the stem
age `x₀`. -/
def ValidSkyline {k : ℕ} (S : Skyline k) (x₀ : ℝ) : Prop :=
  S.times 0 = 0 ∧ StrictMono S.times ∧
    (∀ i, S.times i < x₀) ∧ (∀ i, 0 < S.birth i) ∧ (∀ i, 0 ≤ S.death i)

/-- Step-function evaluation, right-continuous in age at each rate-change time: the value `v i`
on `[tᵢ, tᵢ₊₁)`, `v 0` before `t₁` and `v k` from `tₖ` on. -/
noncomputable def rateAt {k : ℕ} (S : Skyline k) (v : Fin (k + 1) → ℝ) (t : ℝ) : ℝ :=
  v 0 + ∑ i : Fin k, if S.times i.succ ≤ t then v i.succ - v i.castSucc else 0

/-- Cumulative event hazard along one lineage as age decreases from `h` to `s`. -/
noncomputable def eventHazard {k : ℕ} (S : Skyline k) (s h : ℝ) : ℝ :=
  ∫ t in s..h, rateAt S S.birth t + rateAt S S.death t

/-- Independent event-clock and birth/death uniforms, indexed by binary-heap vertices. -/
abbrev SkylineNoise := (ℕ × Fin 2) → unitInterval

noncomputable def noiseLaw : Measure SkylineNoise :=
  Measure.infinitePi (fun _ : ℕ × Fin 2 => (volume : Measure unitInterval))

/-- Inverse integrated hazard for the next event: with `e = -log u`, the largest age
`s ∈ [0, h]` whose hazard to `h` reaches `e`, if `e` is below the hazard to the present; `none`
means reaching the present. Endpoint uniforms and parameters outside the skyline domain are
totalized. -/
noncomputable def nextEventAge {k : ℕ} (S : Skyline k) (h : ℝ)
    (u : unitInterval) : Option ℝ := by
  classical
  let e := -Real.log (u : ℝ)
  exact if e < eventHazard S 0 h then
    some (sSup {s : ℝ | s ∈ Set.Icc 0 h ∧ e ≤ eventHazard S s h}) else none

/-- Prune extinct daughters and suppress unary vertices. A nonempty reconstructed planar
binary tree is represented by the divergence ages between consecutive extant leaves. -/
def pruneBirth (t : ℝ) : Option (List ℝ) → Option (List ℝ) → Option (List ℝ)
  | none, right => right
  | left, none => left
  | some left, some right => some (left ++ [t] ++ right)

/-- Generation-truncated reconstructed genealogy from one founding lineage of age `h`.
An event has the skyline's integrated clock, and is a birth with probability
`λ(t) / (λ(t) + μ(t))`; its daughters use disjoint independent noise coordinates. -/
noncomputable def truncatedTree {k : ℕ} (S : Skyline k) (u : SkylineNoise) :
    ℕ → ℕ → ℝ → Option (List ℝ)
  | 0, _, _ => none
  | d + 1, a, h =>
      match nextEventAge S h (u (a, 0)) with
      | none => some []
      | some t =>
          if (u (a, 1) : ℝ) < rateAt S S.birth t /
              (rateAt S S.birth t + rateAt S S.death t) then
            pruneBirth t (truncatedTree S u d (2 * a + 1) t)
              (truncatedTree S u d (2 * a + 2) t)
          else none

/-- The eventual generation-truncation limit of `truncatedTree S u d 0 h` as the depth `d`
grows. Noise for which the truncations never stabilize is assigned extinction. -/
noncomputable def reconstructedTree {k : ℕ} (S : Skyline k) (h : ℝ)
    (u : SkylineNoise) : Option (List ℝ) := by
  classical
  exact if hs : ∃ tree, ∃ d₀ : ℕ, ∀ d ≥ d₀, truncatedTree S u d 0 h = tree then
    hs.choose else none

def speciesCount : Option (List ℝ) → ℕ
  | none => 0
  | some tree => tree.length + 1

/-- Cut the consecutive-leaf depth representation. Above-cut depths retain the resolved
upper topology; runs joined by below-cut depths become positive descendant counts. -/
noncomputable def cutTree (xcut : ℝ) : List ℝ → List ℝ × List ℕ
  | [] => ([], [1])
  | t :: tree =>
      let (upper, counts) := cutTree xcut tree
      if xcut < t then (t :: upper, 1 :: counts)
      else (upper, match counts with | [] => [1] | c :: cs => (c + 1) :: cs)

/-- The observation at cut age `xcut` of the reconstructed tree of one lineage of stem age `x₀`:
`cutTree xcut` applied to `reconstructedTree S x₀ u`, giving the above-cut divergence ages and
the clade counts. Empty lists represent extinction; every surviving cut observation has at least
one clade. -/
noncomputable def cutObservation {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ)
    (u : SkylineNoise) : List ℝ × List ℕ :=
  match reconstructedTree S x₀ u with
  | none => ([], [])
  | some tree => cutTree xcut tree

/-- Consecutive-leaf divergence ages determine the resolved planar topology by recursive
splitting at the largest age. A decreasing permutation records its ordered branching times. -/
abbrev UpperTree (n : ℕ) := Fin (n - 1) → ℝ

abbrev CladeSizes (n : ℕ) := Fin n → ℕ

def ValidUpperTree {n : ℕ} (x₀ xcut : ℝ) (t : UpperTree n) : Prop :=
  (∀ i, xcut < t i ∧ t i < x₀) ∧
    ∃ rank : Equiv.Perm (Fin (n - 1)), StrictAnti (t ∘ rank)

noncomputable def upperCoordinates {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ)
    (u : SkylineNoise) : UpperTree n :=
  fun i => (cutObservation S x₀ xcut u).1.getD i.val 0

/-- The unnormalized upper-tree law includes survival of all `n` cut lineages.
No descendant-count allocation is supplied to this marginal. -/
noncomputable def upperLaw {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ) :
    Measure (UpperTree n) :=
  Measure.map (upperCoordinates S x₀ xcut n)
    (noiseLaw.restrict {u | (cutObservation S x₀ xcut u).2.length = n})

/-- The upper-tree measure for a specified clade-size vector, before any conditioning on
continuous branching times. Its density is the higher-level phylogeny likelihood. -/
noncomputable def cladeLaw {k : ℕ} (S : Skyline k) (x₀ xcut : ℝ) (n : ℕ)
    (v : CladeSizes n) : Measure (UpperTree n) :=
  Measure.map (upperCoordinates S x₀ xcut n)
    (noiseLaw.restrict {u | (cutObservation S x₀ xcut u).2 = List.ofFn v})

/-- For a single lineage of age `t`, condition only on the positive-probability survival
of its descendant population to the present. -/
noncomputable def survivingLineageLaw {k : ℕ} (S : Skyline k) (t : ℝ) :
    Measure SkylineNoise :=
  cond noiseLaw {u | 1 ≤ speciesCount (reconstructedTree S t u)}

/-- **Clade sizes enter the higher-level phylogeny likelihood only through total richness.**
For a finite birth–death skyline started from one lineage at stem age `x₀`, there are
functions `p₀` and `q` taking values in `[0,1)` at every age `0 ≤ t ≤ x₀`. Here `p₀ t`
is the actual extinction probability, and the unconditional positive descendant probabilities
are `(1-p₀ t) * (1-q t) * (q t)^(j-1)`. Conditional on survival they are geometric.
When rates are constant on `[0,t]` with `λ ≠ μ`, writing `r = λ-μ`,
`p₀ t = μ * (1-exp(-r*t)) / (λ-μ*exp(-r*t))` and
`q t = λ * (1-exp(-r*t)) / (λ-μ*exp(-r*t))`. The constant-rate premise uses `[0,t)`:
an instantaneous rate change at the initial age does not alter the descendant law.

For `0 < xcut < x₀` and each positive number `n` of surviving cut lineages,
the actual upper-tree marginal and the measures for specified clade-size vectors have
nonnegative measurable density versions `g` and `f`. For every resolved upper tree and
positive vector `v`, writing `m = ∑ i, v i`,
`f(t,v) = g(t) * ∏ i, ((1-q xcut) * (q xcut)^(v i-1))
        = g(t) * (1-q xcut)^n * (q xcut)^(m-n)`.
Thus equal total richness gives equal likelihood at fixed upper tree and rates.
The upper density includes survival and has no clade-size argument. Densities are extended
by zero outside the admissible upper-tree domain; planar consecutive-leaf coordinates retain
both resolved topology and ordered branching ages. No exact branching-time event is conditioned
on. The general skyline assertions include equal birth and death rates.

Sources: T. Stadler and J. Smrckova, "Estimating shifts in diversification rates based on
higher-level phylogenies", Biology Letters (2016), Sections 2(a–b) and 3(a), Eq. (3.1),
https://doi.org/10.1098/rsbl.2016.0273; D. G. Kendall, "On some modes of population growth
leading to R. A. Fisher's logarithmic series distribution", Biometrika 35 (1948), 6–15,
https://doi.org/10.1093/biomet/35.1-2.6. -/
public theorem_wanted higherLevelPhylogeny_likelihood_richness {k : ℕ} (S : Skyline k)
    (x₀ xcut : ℝ) (hS : ValidSkyline S x₀) (hcut : 0 < xcut) (hstem : xcut < x₀) :
    ∃ p₀ q : ℝ → ℝ,
      (∀ t : ℝ, 0 ≤ t → t ≤ x₀ →
        0 ≤ p₀ t ∧ p₀ t < 1 ∧ 0 ≤ q t ∧ q t < 1 ∧
        noiseLaw {u | speciesCount (reconstructedTree S t u) = 0} =
          ENNReal.ofReal (p₀ t) ∧
        (∀ j : ℕ, 1 ≤ j →
          noiseLaw {u | speciesCount (reconstructedTree S t u) = j} =
            ENNReal.ofReal ((1 - p₀ t) * (1 - q t) * (q t) ^ (j - 1))) ∧
        (∀ j : ℕ, 1 ≤ j →
          (survivingLineageLaw S t)
              {u | speciesCount (reconstructedTree S t u) = j} =
            ENNReal.ofReal ((1 - q t) * (q t) ^ (j - 1))) ∧
        (∀ lam mu : ℝ,
          (∀ s ∈ Set.Ico 0 t, rateAt S S.birth s = lam ∧ rateAt S S.death s = mu) →
          lam ≠ mu →
          p₀ t = mu * (1 - Real.exp (-(lam - mu) * t)) /
            (lam - mu * Real.exp (-(lam - mu) * t)) ∧
          q t = lam * (1 - Real.exp (-(lam - mu) * t)) /
            (lam - mu * Real.exp (-(lam - mu) * t)))) ∧
      (∀ n : ℕ, 1 ≤ n →
        ∃ (g : UpperTree n → ℝ) (f : UpperTree n → CladeSizes n → ℝ),
          Measurable g ∧ (∀ t, 0 ≤ g t) ∧
          (∀ t, ¬ ValidUpperTree x₀ xcut t → g t = 0) ∧
          upperLaw S x₀ xcut n = volume.withDensity (fun t => ENNReal.ofReal (g t)) ∧
          (∀ v, Measurable (fun t => f t v) ∧ (∀ t, 0 ≤ f t v) ∧
            cladeLaw S x₀ xcut n v =
              volume.withDensity (fun t => ENNReal.ofReal (f t v))) ∧
          (∀ (t : UpperTree n) (v : CladeSizes n), (∀ i, 1 ≤ v i) →
            n ≤ ∑ i, v i ∧
            f t v = g t * ∏ i, ((1 - q xcut) * (q xcut) ^ (v i - 1)) ∧
            f t v = g t * (1 - q xcut) ^ n * (q xcut) ^ ((∑ i, v i) - n)) ∧
          (∀ (t : UpperTree n) (v w : CladeSizes n),
            (∀ i, 1 ≤ v i) → (∀ i, 1 ≤ w i) →
            (∑ i, v i) = (∑ i, w i) → f t v = f t w))

end WantedExt.Biology.HigherLevelPhylogenyRichnessWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.Phylogenetics.BranchingCoalescingOffspringLaw
public import Mathlib.Algebra.ContinuedFractions.Basic
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.EventJumpHold
import Mathlib.Data.Fin.Tuple.Basic

/-!
# Reproduction times and growth of the tree of colors

The mutation count of the founding color does not determine the times at which it reproduces.
Here the same rates drive a continuous-time chain on vectors of lineage counts. Color zero is
the founder; extinct colors retain their zero coordinate, so a mutation always creates a new
color. The targets concern this chain, not an arbitrary process with a prescribed asymptotic law.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Phylogenetics.BranchingCoalescing
open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion.JumpHold (path inputMeasure)
open scoped Topology ENNReal NNReal

namespace Phylogenetics.BranchingCoalescing.ColorGrowth

/-- A population of `n` colors, in order of creation, stores one natural lineage count for each
color. A zero count means extinct; `n` counts all colors ever created, not just the living ones.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2, encoded by counts here. -/
abbrev Population := Σ n : ℕ, Fin n → ℕ

/-- An input trajectory for the color-count chain consists of successive pairs: a random
next-state map on color-count vectors and an independent unit exponential holding clock.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2; jump–hold representation. -/
abbrev ClockInput := ℕ → (Population → Population) × ℝ

-- Events at a coordinate with j lineages: split, mutation, or unmarked downward jump.
-- Death and same-color coalescence have the same successor, so their rates add.
private def rate (r : Rates) {n : ℕ} (e : Fin n × Fin 3) (x : Fin n → ℕ) : ℝ :=
  let j := x e.1
  if e.2 = 0 then j else if e.2 = 1 then j * r.mutation
  else j * (r.death + (j - 1 : ℕ) * r.coal)

private theorem rate_nonneg (r : Rates) {n : ℕ} (e : Fin n × Fin 3) (x : Fin n → ℕ) :
    0 ≤ rate r e x := by
  have := r.mutation_pos
  have := r.death_pos
  have := r.coal_pos
  unfold rate
  split_ifs <;> positivity

private def successor {n : ℕ} (e : Fin n × Fin 3) (x : Fin n → ℕ) : Population :=
  if e.2 = 0 then ⟨n, Function.update x e.1 (x e.1 + 1)⟩ else
    let y := Function.update x e.1 (x e.1 - 1)
    if e.2 = 1 then ⟨n + 1, Fin.snoc y 1⟩ else ⟨n, y⟩

private def holdingRate (r : Rates) (x : Population) : ℝ :=
  MathlibExt.Probability.Process.EventJumpHold.holdRate (rate r) x.2

private def jump (r : Rates) (x : Population) : PMF Population :=
  if h : MathlibExt.Probability.Process.EventJumpHold.totalRate (rate r) x.2 = 0 then PMF.pure x
  else (MathlibExt.Probability.Process.EventJumpHold.eventPMF (rate r) (rate_nonneg r) x.2 h).map
    (fun e => successor e x.2)

/-- For strictly positive `α, β, μ`, the inputs have the independent jump–hold law. In a color
of size `j` the split, mutation, and combined death/coalescence rates are `j`, `jμ`, and
`j(α + (j-1)β)`. A mutation transfers one lineage to a new singleton color. At extinction
there are only fictitious unit-rate self steps.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §§1.2, 2.1. -/
@[no_expose] def inputLaw (r : Rates) : Measure ClockInput := inputMeasure (jump r)

/-- For positive `α, β, μ`, the independent jump and exponential-clock inputs have total
probability one.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §1.2; jump–hold representation. -/
instance inputLaw_isProbabilityMeasure (r : Rates) : IsProbabilityMeasure (inputLaw r) :=
  inferInstanceAs (IsProbabilityMeasure (inputMeasure (jump r)))

/-- For positive `α, β, μ`, the population at nonnegative time `t` is the jump–hold path
started from one color with one lineage, with rates `j`, `jμ`, `j(α + (j-1)β)` per color of
size `j`. As in `JumpHold.path`, the initial state is returned on inputs with no jump time
after `t`. The process is read under `inputLaw`, not under arbitrary input laws.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §§1.2, 2.1. -/
@[no_expose] def population (r : Rates) (ω : ClockInput) (t : ℝ) : Population :=
  path (holdingRate r) ⟨1, fun _ => 1⟩ ω t

private def founderCount (x : Population) : ℕ := if h : 0 < x.1 then x.2 ⟨0, h⟩ else 0

/-- For positive `α, β, μ` and real `λ`, the discounted reproduction intensity of the founding
color is `μ E[∫₀^∞ X(t) exp(-λt) dt]`, where `X(t)` is the count in the founding coordinate.
The nonnegative extended integral allows infinity rather than assigning zero to divergence.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Propositions 2.8 and 2.9. -/
@[no_expose] def discountedReproduction (r : Rates) (lam : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal r.mutation * ∫⁻ ω, ∫⁻ t in Set.Ioi (0 : ℝ),
    (founderCount (population r ω t) : ℝ≥0∞) * ENNReal.ofReal (Real.exp (-lam * t))
      ∂volume ∂inputLaw r

/-- For strictly positive `α, β, μ`, `Z(t)` is the number of coordinates of the population with
positive lineage count at nonnegative time `t`; extinct colors do not contribute.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, §2.3. -/
def livingColors (r : Rates) (ω : ClockInput) (t : ℝ≥0) : ℕ :=
  let x := population r ω t
  (Finset.univ.filter fun i : Fin x.1 => 0 < x.2 i).card

private def scaledCount (r : Rates) (lam : ℝ) (t : ℝ≥0) (ω : ClockInput) : ℝ :=
  Real.exp (-lam * t) * livingColors r ω t

/-- For strictly positive `α, β, μ`, there is exactly one real `λ` solving
`μ E[∫₀^∞ X(t) exp(-λt) dt] = 1` for the founding color starting from one lineage.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Proposition 2.9. -/
theorem_wanted malthusian_equation (r : Rates) : ∃! lam : ℝ, discountedReproduction r lam = 1

/-- For strictly positive `α, β, μ`, any real solution `λ` of the discounted reproduction
equation has the sign of `E[M] - 1`, including equality at criticality. Here `M` has the
founding color offspring law with the same rates.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Proposition 2.9. -/
theorem_wanted malthusian_sign (r : Rates) (lam : ℝ) : discountedReproduction r lam = 1 →
  let m := MathlibExt.Probability.GaltonWatson.mean (r.offspring 0).toMeasure
  (lam < 0 ↔ m < 1) ∧ (lam = 0 ↔ m = 1) ∧ (0 < lam ↔ 1 < m)

/-- For positive `α, β, μ` and a real discount rate `λ`, write `X(t)` for the number of
lineages of the founding color. The renewal ratio is the integral of `exp(-λt) P(X(t) > 0)`
over positive times, divided by `μ` times the integral of `t exp(-λt) E[X(t)]`. In the
supercritical growth target `λ` solves the Malthusian equation. Outside that setting the
expression uses Lean's total real integrals and division (zero for a zero denominator).

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Proposition 2.8 (reproduction intensity);
the ratio comes from the mean renewal equation for the living-color count in §2.3. -/
@[no_expose] def renewalLimitMean (r : Rates) (lam : ℝ) : ℝ :=
  let X (t : ℝ) (ω : ClockInput) := founderCount (population r ω t)
  (∫ t in Set.Ioi (0 : ℝ), Real.exp (-lam * t) * (inputLaw r).real {ω | 0 < X t ω}) /
    (r.mutation * ∫ t in Set.Ioi (0 : ℝ), t * Real.exp (-lam * t) *
      (∫ ω, (X t ω : ℝ) ∂inputLaw r))

/-- For positive `α, β, μ`, mean founding offspring `E[M] > 1`, and a real solution `λ` of the
reproduction equation, the target is almost-sure and mean-square convergence of `exp(-λt) Z(t)`
to a square-integrable `W`, positive almost surely on survival (`Z(t) > 0` for every `t ≥ 0`).
Its mean is the positive renewal ratio `C`: the discounted founding-color survival
integral divided by the first moment of the discounted reproduction intensity. Proposition
2.9(i) prints `E[W] = 1` for the raw count. Mean one requires dividing the count by `C`.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Propositions 2.8 and 2.9(i); the mean
normalization is corrected using the renewal equation, not asserted by Proposition 2.9(i). -/
theorem_wanted supercritical_living_colors_limit (r : Rates) (lam : ℝ) :
    discountedReproduction r lam = 1 →
    1 < MathlibExt.Probability.GaltonWatson.mean (r.offspring 0).toMeasure →
    0 < renewalLimitMean r lam ∧
      ∃ W : ClockInput → ℝ, Measurable W ∧ MemLp W 2 (inputLaw r) ∧
      (∫ ω, W ω ∂inputLaw r) = renewalLimitMean r lam ∧
      (∀ᵐ ω ∂inputLaw r, (∀ t : ℝ≥0, 0 < livingColors r ω t) → 0 < W ω) ∧
      (∀ᵐ ω ∂inputLaw r, Tendsto (fun t => scaledCount r lam t ω) atTop (𝓝 (W ω))) ∧
      (∀ t : ℝ≥0, MemLp (scaledCount r lam t) 2 (inputLaw r)) ∧
      Tendsto (fun t => ∫⁻ ω, ENNReal.ofReal ((scaledCount r lam t ω - W ω) ^ 2) ∂inputLaw r)
        atTop (𝓝 0)

/-- For strictly positive `α, β, μ` and `|z| < 1`, the zero-tail approximants of the complex
continued fraction converge to the sum of the founding offspring power series. In Gauss's
plus-sign convention its `k`th numerator is `-(α + kβ + μz)` and its `k`th denominator is
`1 + α + μ + kβ`, with zero head; the offspring PGF is the negative of this fraction.

Sources: Bienvenu and Duchamps, arXiv:2211.02407v2, Theorem 2.5 and its proof. -/
theorem_wanted complex_continued_fraction (r : Rates) (z : ℂ) : ‖z‖ < 1 →
    let g : GenContFract ℂ := ⟨0, Stream'.Seq.ofStream fun k : ℕ =>
      ⟨-((r.death + k * r.coal : ℝ) + (r.mutation : ℂ) * z),
        ((1 + r.death + r.mutation + k * r.coal : ℝ) : ℂ)⟩⟩
    Tendsto (fun n => -g.convs' n) atTop (𝓝 ((r.offspringSeries 0).sum z))

end Phylogenetics.BranchingCoalescing.ColorGrowth

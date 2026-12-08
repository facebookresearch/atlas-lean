/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Martingale.FunctionalCLT
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.JumpHold
public import Mathlib.Analysis.Calculus.LineDeriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp

/-!
# Two-type logistic branching processes with mutation and their frequency diffusion

Individuals have one of two types, `+` and `-`. With carrying capacity `K`, an individual of type
`±` is replaced by `i` children at rate `μ± {i}` (`i = 0` is a death), dies from competition at
rate `m / K` times the population size, and changes its type at rate `θ± / K` (from `+` to `-`
at rate `θp / K`, from `-` to `+` at rate `θm / K`): the two-type logistic branching process with
mutation of Dai Pra and Kern (2026, Section 2). The numbers `(n₊, n₋)` of individuals of the two
types form a continuous-time Markov chain whose rate of jumping from `x` to `y ≠ x` is the mass of
`rateMeasure … x` at `y` (their Eq. (2), with the death rate `n₋ μm {0} + n₋ (n₊ + n₋) m / K` of
type `-` that their description of the individuals gives). The chain is built by the jump–hold
construction `JumpHold.path` (Norris 1997, §2.6) from an initial state with law `ν` and an
independent i.i.d. sequence of steps (`law`, `path`).

Dai Pra and Kern (2026, Theorem 2) let `K → ∞` with mean net reproduction rates
`∑ᵢ (i - 1) μ± {i} = m + s± / K + o(1 / K)` (`offspringMean`) and second moments
`∑ᵢ (i - 1)² μ± {i} → v±` (`offspringSecondMoment`), start the population at carrying capacity,
and identify the limit in law of `(n₊, n₋)(K t) / K` as `(1 - W, W)`, where `W` solves the
Gillespie–Wright–Fisher equation `dW = b(W) dt + √(σ²(W)) dB` with
`b(w) = -((sp - vp) - (sm - vm)) w (1 - w) + θp (1 - w) - θm w` and a squared noise coefficient
`σ²` discussed below. Here `gillespieWrightFisherGenerator` is the generator
`b f' + σ² f'' / 2` of this equation with `σ²(w) = (m + vp w + vm (1 - w)) w (1 - w)`, and
`IsGillespieWrightFisherSolution` its martingale problem.
`WantedExt.Probability.BranchingProcess.LogisticTwoTypeWanted` states the convergence of the
fraction of type `-` (`frequencyPath`) in the Skorokhod space `D([0, T])` (`toSkorokhod`).

## The squared noise coefficient

The statement of Dai Pra and Kern (2026, Theorem 2; Eq. (5)) prints
`(m + vm) w (1 - w) - (vp - vm) w² (1 - w)` for `σ²(w)`. Their proof (Section 5) identifies the
limit by Katzenberger's method. They expand the generator of `(n₊, n₋)(K t) / K` into `K` times a
drift that pushes the process onto the line `x₊ + x₋ = 1` (`fastDrift`) plus terms of order `1`
that converge to `slowGenerator` (whose second-order coefficients `x₊ (vp + m (x₊ + x₋))` and
`x₋ (vm + m (x₊ + x₋))` are those of their expansion and of their `c₁₁`, `c₂₂`; their display of
the limit operator `B` writes `m (x₊ + x₋)² Δ f` instead), and apply Katzenberger's formula (their
Eq. (18)) with these coefficients and the projection `x ↦ x / (x₊ + x₋)` onto the line. The
generator they obtain at the end of the proof has the squared noise coefficient
`(m + vp w + vm (1 - w)) w (1 - w) = (m + vm) w (1 - w) + (vp - vm) w² (1 - w)`, with the plus
sign, which Kern (2025, Theorem 7.2; Eq. (7.7)) prints; its display omits the factor `1 / 2` of the
second-order term of Eq. (18), which `gillespieWrightFisherGenerator` has. Here the fraction
`x₋ / (x₊ + x₋)` of type `-` (`frequency`) does not move along the drift (`fastDrift_frequency`),
and on the line, the terms of order `1` applied to `φ` of the frequency give the
Gillespie–Wright–Fisher generator applied to `φ`, with that coefficient
(`slowGenerator_comp_frequency`).

## Moment duality

Without mutation from `-` to `+` (`θm = 0`), the generator maps `y ↦ y ^ n` to
`dualGenerator (m + vm) θp ((sp - vp) - (sm - vm))` applied to `k ↦ w ^ k`, plus
`(vm - vp) C(n, 2) (w ^ (n + 1) - w ^ n)` (`gillespieWrightFisherGenerator_pow`); when
`m + vm ≥ 0`, `θp ≥ 0` and `(sp - vp) - (sm - vm) ≥ 0`, `dualGenerator (m + vm) θp …` is the
generator of a branching–coalescing chain with killing. With equal variances `vp = vm = v` the
extra term vanishes (`gillespieWrightFisherGenerator_pow_eq_dualGenerator`), and when `m + v ≥ 0`,
`θp ≥ 0` and `sp ≥ sm` the dual chain jumps from `n` to `n - 1` at rate `(m + v) C(n, 2) + θp n`
and to `n + 1` at rate `(sp - sm) n`: the rates of the limit of the lineage-counting process of
the ancestral selection graph in Dai Pra and Kern (2026, Theorem 3; Eq. (11)).

## Main definitions

* `offspringMean`, `offspringSecondMoment`: `∑ᵢ (i - 1) μ {i}` and `∑ᵢ (i - 1)² μ {i}`.
* `rateMeasure`: the jump rates of `(n₊, n₋)`.
* `holdRate`, `jumpPMF`, `law`, `path`: the jump–hold chain of a family of jump rates.
* `frequency`, `toSkorokhod`, `frequencyPath`, `restrictPath`: the fraction of type `-` and the
  paths in `D([0, T])`.
* `gillespieWrightFisherGenerator`, `IsGillespieWrightFisherSolution`: the limiting diffusion.
* `slowGenerator`, `fastDrift`: the terms of order `1` and the drift of order `K` at carrying
  capacity.
* `dualGenerator`: the generator of the dual chain (when its rates are nonnegative).

## Main results

* `holdRate_mul_jumpPMF`: the holding rate times the probability of a jump to `y` is `κ x {y}`,
  so the chain jumps from `x` to `y ≠ x` at rate `κ x {y}` (Norris 1997, §2.6).
* `fastDrift_frequency`: the drift of order `K` does not move the frequency.
* `slowGenerator_comp_frequency`: Katzenberger's computation; on the line `x₊ + x₋ = 1`, the
  terms of order `1` applied to a function of the frequency give the Gillespie–Wright–Fisher
  generator.
* `gillespieWrightFisherGenerator_pow`, `gillespieWrightFisherGenerator_pow_eq_dualGenerator`:
  moment duality at the level of generators.

## References

* M. Dai Pra and J. Kern, *Multi-type logistic branching processes with selection: frequency
  process and genealogy for large carrying capacities*, Electron. J. Probab. 31 (2026),
  doi:10.1214/26-EJP1592; sections, theorems and equations numbered as in arXiv:2507.12601v1.
* J. Kern, *Scaling limits in interacting particle systems*, PhD thesis, Technische Universität
  Berlin (2025), doi:10.14279/depositonce-23341, Chapter 7.
* G. Katzenberger, *Solutions of a stochastic differential equation forced onto a manifold by a
  large drift*, Ann. Probab. 19 (1991), 1587–1628.
* J. R. Norris, *Markov Chains*, Cambridge University Press, 1997, §2.6.
* P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley (1999), §12.
-/

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped ENNReal NNReal

namespace MathlibExt.Probability.LogisticBranching

open MathlibExt.Biology.Dynamics.StochasticCRNNonExplosion
open MathlibExt.Probability.Martingale (SkorokhodSpace)

/-! ### The offspring rate measures -/

/-- The **mean net reproduction rate** `∑ᵢ (i - 1) μ {i}` of an offspring rate measure `μ` on `ℕ`
(an individual is replaced by `i` children at rate `μ {i}`): the Bochner integral of `i ↦ i - 1`,
which is `0` when that function is not `μ`-integrable. -/
noncomputable def offspringMean (μ : Measure ℕ) : ℝ :=
  ∫ i, ((i : ℝ) - 1) ∂μ

/-- The **second moment** `∑ᵢ (i - 1)² μ {i}` of the net offspring number under an offspring rate
measure `μ` on `ℕ`: the Bochner integral of `i ↦ (i - 1) ^ 2`, which is `0` when that function is
not `μ`-integrable. -/
noncomputable def offspringSecondMoment (μ : Measure ℕ) : ℝ :=
  ∫ i, ((i : ℝ) - 1) ^ 2 ∂μ

/-! ### The jump rates -/

/-- The **jump rates of the two-type logistic branching process with mutation** with offspring
rate measures `μp`, `μm` on `ℕ`, competition parameter `m`, mutation parameters `θp`, `θm` and
carrying capacity `K`, from the state `x = (n₊, n₋)` of numbers of individuals of types `+` and
`-`: the measure on `ℕ × ℕ` that is the sum of
* `n₊ μp {i}` at `(n₊ - 1 + i, n₋)` and `n₋ μm {i}` at `(n₊, n₋ - 1 + i)`, for every `i`
  (an individual replaced by `i` children; `i = 1` leaves the numbers unchanged);
* `n₊ (n₊ + n₋) m / K` at `(n₊ - 1, n₋)` and `n₋ (n₊ + n₋) m / K` at `(n₊, n₋ - 1)` (deaths from
  competition);
* `n₊ θp / K` at `(n₊ - 1, n₋ + 1)` and `n₋ θm / K` at `(n₊ + 1, n₋ - 1)` (changes of type),

with truncated subtraction on `ℕ` and `m / 0 = θp / 0 = θm / 0 = 0`. -/
noncomputable def rateMeasure (μp μm : Measure ℕ) (m θp θm : ℝ≥0) (K : ℕ) (x : ℕ × ℕ) :
    Measure (ℕ × ℕ) :=
  (x.1 : ℝ≥0∞) • μp.map (fun i => (x.1 - 1 + i, x.2)) +
    (x.2 : ℝ≥0∞) • μm.map (fun i => (x.1, x.2 - 1 + i)) +
    ((x.1 : ℝ≥0) * (x.1 + x.2) * m / K) • Measure.dirac (x.1 - 1, x.2) +
    ((x.2 : ℝ≥0) * (x.1 + x.2) * m / K) • Measure.dirac (x.1, x.2 - 1) +
    ((x.1 : ℝ≥0) * θp / K) • Measure.dirac (x.1 - 1, x.2 + 1) +
    ((x.2 : ℝ≥0) * θm / K) • Measure.dirac (x.1 + 1, x.2 - 1)

-- Every map out of the discrete space `ℕ` is measurable.
private theorem measurable_nat_prod (f : ℕ → ℕ × ℕ) : Measurable f :=
  measurable_from_nat

-- The total jump rate out of a state `x = (n₊, n₋)`:
-- `n₊ μp(ℕ) + n₋ μm(ℕ) + (n₊ + n₋)² m / K + n₊ θp / K + n₋ θm / K`, with
-- `m / 0 = θp / 0 = θm / 0 = 0`.
theorem rateMeasure_univ (μp μm : Measure ℕ) (m θp θm : ℝ≥0) (K : ℕ) (x : ℕ × ℕ) :
    rateMeasure μp μm m θp θm K x univ =
      x.1 * μp univ + x.2 * μm univ +
        (((x.1 : ℝ≥0) + x.2) ^ 2 * m / K + (x.1 : ℝ≥0) * θp / K + (x.2 : ℝ≥0) * θm / K : ℝ≥0) := by
  have h : (x.1 : ℝ≥0) * (x.1 + x.2) * m / K + (x.2 : ℝ≥0) * (x.1 + x.2) * m / K +
      (x.1 : ℝ≥0) * θp / K + (x.2 : ℝ≥0) * θm / K =
      ((x.1 : ℝ≥0) + x.2) ^ 2 * m / K + (x.1 : ℝ≥0) * θp / K + (x.2 : ℝ≥0) * θm / K := by
    ring
  simp only [rateMeasure, add_apply, smul_apply,
    Measure.map_apply (measurable_nat_prod _) MeasurableSet.univ, preimage_univ,
    Measure.dirac_apply_of_mem (mem_univ _), smul_eq_mul, mul_one, ENNReal.smul_def]
  rw [← h, ENNReal.coe_add, ENNReal.coe_add, ENNReal.coe_add]
  ring

/-! ### The jump–hold chain of a family of jump rates -/

section JumpHoldChain

variable {S : Type*} [MeasurableSpace S]

open Classical in
/-- The **holding rate** of the jump–hold chain with jump rates `κ`: the total rate `κ x univ` out
of `x` when it is positive and finite, and `1` otherwise (`jumpPMF` then keeps the state). -/
noncomputable def holdRate (κ : S → Measure S) (x : S) : ℝ :=
  if κ x univ = 0 ∨ κ x univ = ∞ then 1 else (κ x univ).toReal

-- The holding rate is positive.
theorem holdRate_pos (κ : S → Measure S) (x : S) : 0 < holdRate κ x := by
  unfold holdRate
  split_ifs with h
  · exact one_pos
  · push Not at h
    exact ENNReal.toReal_pos h.1 h.2

variable [Countable S] [MeasurableSingletonClass S]

-- On a countable space with measurable singletons, a measure is the sum of its point masses.
private theorem tsum_measure_singleton (μ : Measure S) : ∑' y, μ {y} = μ univ := by
  simpa using μ.tsum_indicator_apply_singleton univ MeasurableSet.univ

open Classical in
/-- The **jump law** of the jump–hold chain with jump rates `κ` on a countable space `S` with
measurable singletons: from a state `x` whose total rate `κ x univ` is positive and finite, the
next state is `y` with probability `κ x {y} / κ x univ` (`PMF.normalize`); any other state is
kept. -/
noncomputable def jumpPMF (κ : S → Measure S) (x : S) : PMF S :=
  if h : κ x univ = 0 ∨ κ x univ = ∞ then PMF.pure x
  else
    PMF.normalize (fun y => κ x {y})
      (by rw [tsum_measure_singleton]; exact fun h0 => h (Or.inl h0))
      (by rw [tsum_measure_singleton]; exact fun h1 => h (Or.inr h1))

-- From a state whose total rate is positive and finite, the jump law gives `y` the probability
-- `κ x {y} / κ x univ`.
theorem jumpPMF_apply {κ : S → Measure S} {x : S} (h0 : κ x univ ≠ 0) (h1 : κ x univ ≠ ∞)
    (y : S) : jumpPMF κ x y = κ x {y} / κ x univ := by
  have h : ¬(κ x univ = 0 ∨ κ x univ = ∞) := by tauto
  simp only [jumpPMF, h, ↓reduceDIte, PMF.normalize_apply, tsum_measure_singleton, div_eq_mul_inv]

/-- **The jump rates of the chain.** On a countable space with measurable singletons, from a state
whose total rate is positive and finite, the holding rate times the probability of jumping to `y`
is the real number `κ x {y}`. -/
theorem holdRate_mul_jumpPMF {κ : S → Measure S} {x : S} (h0 : κ x univ ≠ 0) (h1 : κ x univ ≠ ∞)
    (y : S) : holdRate κ x * (jumpPMF κ x y).toReal = (κ x {y}).toReal := by
  have h : ¬(κ x univ = 0 ∨ κ x univ = ∞) := by tauto
  have hy : κ x {y} ≠ ∞ := ne_top_of_le_ne_top h1 (measure_mono (subset_univ _))
  rw [jumpPMF_apply h0 h1, holdRate, ite_eq_right h, ENNReal.toReal_div]
  field_simp [ENNReal.toReal_ne_zero.mpr ⟨h0, h1⟩]

-- The sample space of the jump–hold chain on `S`: an initial state and the sequence of driving
-- steps, each a random map of `S` and an exponential clock.
abbrev Sample (S : Type*) : Type _ :=
  S × (ℕ → (S → S) × ℝ)

/-- The **law of the jump–hold chain** with jump rates `κ` and initial law `ν` on a countable
space with measurable singletons: the initial state has law `ν`, and the steps are independent of
it and i.i.d., the `k`-th step being a random map that sends each state `x` to an independent draw
from `jumpPMF κ x` and an independent exponential clock of rate `1` (`JumpHold.inputMeasure`). -/
noncomputable def law (κ : S → Measure S) (ν : Measure S) : Measure (Sample S) :=
  ν.prod (JumpHold.inputMeasure (jumpPMF κ))

instance (κ : S → Measure S) (ν : Measure S) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (law κ ν) := by
  unfold law
  infer_instance

-- The initial state of the jump–hold chain has law `ν`.
theorem law_map_fst (κ : S → Measure S) (ν : Measure S) [IsProbabilityMeasure ν] :
    (law κ ν).map Prod.fst = ν := by
  simp [law]

/-- The **path of the jump–hold chain** with jump rates `κ`: at time `s`, the state reached from
the initial state `ω.1` by the steps `ω.2`, holding at each state `x` for its clock divided by
`holdRate κ x` (`JumpHold.path`). If no jump time exceeds `s`, the path takes the junk value
`ω.1` of `JumpHold.path`. -/
noncomputable def path (κ : S → Measure S) (ω : Sample S) (s : ℝ) : S :=
  JumpHold.path (holdRate κ) ω.1 ω.2 s

-- With nonnegative clocks and a positive first clock, the chain is at its initial state at time
-- `0`.
omit [Countable S] [MeasurableSingletonClass S] in
theorem path_zero (κ : S → Measure S) {ω : Sample S} (hE : ∀ j, 0 ≤ (ω.2 j).2)
    (h0 : 0 < (ω.2 0).2) : path κ ω 0 = ω.1 := by
  have h1 : JumpHold.jumpTime (holdRate κ) ω.1 ω.2 (0 + 1) = (ω.2 0).2 / holdRate κ ω.1 := by
    simp [JumpHold.jumpTime, JumpHold.holdingTime, ProbabilityTheory.ctmcJumpChain]
  have h := JumpHold.path_eq_ctmcJumpChain (holdRate_pos κ) (x := ω.1) (ω := ω.2) (s := 0) (k := 0)
    hE (by simp [JumpHold.jumpTime]) (by rw [h1]; exact div_pos h0 (holdRate_pos κ _))
  simpa [path, ProbabilityTheory.ctmcJumpChain] using h

end JumpHoldChain

/-! ### The fraction of type `-` and paths in `D([0, T])` -/

/-- The **fraction of type `-`** `x₋ / (x₊ + x₋)` at `x = (x₊, x₋)`, with `x₋ / 0 = 0`. -/
noncomputable def frequency (x : ℝ × ℝ) : ℝ :=
  x.2 / (x.1 + x.2)

open Classical in
/-- A real function on `[0, T]` as a path of the Skorokhod space `D([0, T])`
(`MathlibExt.Probability.Martingale.SkorokhodSpace`): the function itself when it is càdlàg, and
the zero path otherwise. -/
noncomputable def toSkorokhod {T : ℝ} (f : Icc (0 : ℝ) T → ℝ) : SkorokhodSpace T :=
  if h : IsCadlag f then SkorokhodSpace.mk f h
  else SkorokhodSpace.mk (fun _ => 0) continuous_const.isCadlag

-- A càdlàg function is its own path in `D([0, T])`.
theorem toSkorokhod_of_isCadlag {T : ℝ} {f : Icc (0 : ℝ) T → ℝ} (hf : IsCadlag f)
    (t : Icc (0 : ℝ) T) : toSkorokhod f t = f t := by
  simp [toSkorokhod, hf]

/-- The path on `[0, T]` of a real process `W` indexed by `ℝ≥0`, in `D([0, T])`:
`toSkorokhod` of `t ↦ W t ω`. -/
noncomputable def restrictPath {Ω : Type*} (T : ℝ) (W : ℝ≥0 → Ω → ℝ) (ω : Ω) : SkorokhodSpace T :=
  toSkorokhod fun t => W (Real.toNNReal t) ω

/-- The **path of the fraction of type `-`** on `[0, T]` in time units of `K`, in `D([0, T])`:
`toSkorokhod` of `t ↦ frequency (n₊, n₋)` with `(n₊, n₋) = path κ ω (K t)` the state of the
jump–hold chain with jump rates `κ` at time `K t`. -/
noncomputable def frequencyPath (κ : ℕ × ℕ → Measure (ℕ × ℕ)) (K : ℕ) (T : ℝ)
    (ω : Sample (ℕ × ℕ)) : SkorokhodSpace T :=
  toSkorokhod fun t => frequency (((path κ ω (K * t)).1 : ℝ), ((path κ ω (K * t)).2 : ℝ))

/-! ### The limiting diffusion -/

/-- The **Gillespie–Wright–Fisher generator** with competition parameter `m`, selection parameters
`sp`, `sm`, offspring variances `vp`, `vm` and mutation parameters `θp`, `θm`: for `f : ℝ → ℝ`
and `w : ℝ`,

`L f (w) = (-((sp - vp) - (sm - vm)) w (1 - w) + θp (1 - w) - θm w) f'(w)`
`    + (m + vp w + vm (1 - w)) w (1 - w) / 2 · f''(w)`,

with `f'` and `f''` the first and second derivatives (`deriv`, `0` where a derivative does not
exist): the generator `b f' + σ² f'' / 2` of the equation `dW = b(W) dt + σ(W) dB` with
`b(w) = -((sp - vp) - (sm - vm)) w (1 - w) + θp (1 - w) - θm w` and
`σ²(w) = (m + vp w + vm (1 - w)) w (1 - w)`, the Gillespie–Wright–Fisher equation of Kern (2025,
Eq. (7.7)). -/
noncomputable def gillespieWrightFisherGenerator (m sp sm vp vm θp θm : ℝ) (f : ℝ → ℝ) (w : ℝ) :
    ℝ :=
  (-((sp - vp) - (sm - vm)) * w * (1 - w) + (θp * (1 - w) - θm * w)) * deriv f w +
    (m + vp * w + vm * (1 - w)) * w * (1 - w) / 2 * deriv (deriv f) w

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- `W` solves the **martingale problem for the Gillespie–Wright–Fisher generator** with
parameters `m, sp, sm, vp, vm, θp, θm` (`gillespieWrightFisherGenerator`), with respect to the
filtration `ℱ` and the measure `μ`: `W` takes values in `[0, 1]`, has continuous paths, is
adapted to `ℱ`, and for every `C²` function `f : ℝ → ℝ` the process
`f (W t) - f (W 0) - ∫₀ᵗ gillespieWrightFisherGenerator m sp sm vp vm θp θm f (W s) ds` is an
`ℱ`-martingale. -/
def IsGillespieWrightFisherSolution (m sp sm vp vm θp θm : ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (μ : Measure Ω) (W : ℝ≥0 → Ω → ℝ) : Prop :=
  (∀ t ω, W t ω ∈ Icc (0 : ℝ) 1) ∧ (∀ ω, Continuous fun t => W t ω) ∧ StronglyAdapted ℱ W ∧
    ∀ f : ℝ → ℝ, ContDiff ℝ 2 f →
      Martingale (fun t ω => f (W t ω) - f (W 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ),
          gillespieWrightFisherGenerator m sp sm vp vm θp θm f (W (Real.toNNReal s) ω)) ℱ μ

/-! ### Katzenberger's computation -/

/-- The **operator of order `1`** at carrying capacity with competition parameter `m`, selection
parameters `sp`, `sm`, offspring variances `vp`, `vm` and mutation parameters `θp`, `θm`: for
`f : ℝ × ℝ → ℝ` and `x = (x₊, x₋)`,

`B f (x) = (sp x₊ + θm x₋ - θp x₊) ∂₊ f (x) + (sm x₋ + θp x₊ - θm x₋) ∂₋ f (x)`
`    + (x₊ (vp + m (x₊ + x₋)) ∂₊² f (x) + x₋ (vm + m (x₊ + x₋)) ∂₋² f (x)) / 2`,

with `∂₊`, `∂₋` the derivatives along `(1, 0)` and `(0, 1)` (`lineDeriv`, `0` where they do not
exist). -/
noncomputable def slowGenerator (m sp sm vp vm θp θm : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  (sp * x.1 + θm * x.2 - θp * x.1) * lineDeriv ℝ f x (1, 0) +
    (sm * x.2 + θp * x.1 - θm * x.2) * lineDeriv ℝ f x (0, 1) +
    (x.1 * (vp + m * (x.1 + x.2)) * lineDeriv ℝ (fun y => lineDeriv ℝ f y (1, 0)) x (1, 0) +
      x.2 * (vm + m * (x.1 + x.2)) * lineDeriv ℝ (fun y => lineDeriv ℝ f y (0, 1)) x (0, 1)) / 2

/-- The **drift of order `K`** at carrying capacity, divided by `K`, with competition parameter
`m`: for `f : ℝ × ℝ → ℝ` and `x = (x₊, x₋)`, `m (1 - (x₊ + x₋)) (x₊ ∂₊ f (x) + x₋ ∂₋ f (x))`, with
`∂₊`, `∂₋` as in `slowGenerator`. -/
noncomputable def fastDrift (m : ℝ) (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  m * (1 - (x.1 + x.2)) * (x.1 * lineDeriv ℝ f x (1, 0) + x.2 * lineDeriv ℝ f x (0, 1))

-- `s ↦ b / (a + s + b)` has derivative `-b / (a + t + b) ^ 2` at `t` when `a + t + b ≠ 0`.
private theorem hasDerivAt_div_fst (a b t : ℝ) (h : a + t + b ≠ 0) :
    HasDerivAt (fun s : ℝ => b / (a + s + b)) (-(b / (a + t + b) ^ 2)) t := by
  have h1 : HasDerivAt (fun s : ℝ => a + s + b) 1 t := by
    simpa using ((hasDerivAt_id t).const_add a).add_const b
  have h3 := (h1.inv h).const_mul b
  convert h3 using 1
  · funext s
    simp [div_eq_mul_inv]
  · field_simp

-- `s ↦ (b + s) / (a + (b + s))` has derivative `a / (a + (b + t)) ^ 2` at `t` when
-- `a + (b + t) ≠ 0`.
private theorem hasDerivAt_div_snd (a b t : ℝ) (h : a + (b + t) ≠ 0) :
    HasDerivAt (fun s : ℝ => (b + s) / (a + (b + s))) (a / (a + (b + t)) ^ 2) t := by
  have h1 : HasDerivAt (fun s : ℝ => b + s) 1 t := by
    simpa using (hasDerivAt_id t).const_add b
  have h2 : HasDerivAt (fun s : ℝ => a + (b + s)) 1 t := by
    simpa using ((hasDerivAt_id t).const_add b).const_add a
  convert h1.div h2 h using 1
  field_simp
  ring

-- `s ↦ c / d(s) ^ 2` has derivative `-2 c d' / d(t) ^ 3` at `t` when `d` has derivative `d'` at
-- `t` and `d(t) ≠ 0`.
private theorem hasDerivAt_div_sq {d : ℝ → ℝ} {d' t : ℝ} (c : ℝ) (hd : HasDerivAt d d' t)
    (h : d t ≠ 0) : HasDerivAt (fun s => c / d s ^ 2) (-(2 * c * d' / d t ^ 3)) t := by
  have h2 : HasDerivAt (fun s => d s ^ 2) (2 * d t * d') t := by
    have := (hasDerivAt_pow 2 (d t)).comp t hd
    simpa [Function.comp_def, mul_comm] using this
  convert (hasDerivAt_const t c).div h2 (pow_ne_zero 2 h) using 1
  field_simp
  ring

-- The derivative along `(1, 0)` of `φ` of the frequency.
private theorem lineDeriv_fst {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (y : ℝ × ℝ)
    (hy : y.1 + y.2 ≠ 0) :
    lineDeriv ℝ (fun x => φ (frequency x)) y (1, 0) =
      deriv φ (y.2 / (y.1 + y.2)) * (-(y.2 / (y.1 + y.2) ^ 2)) := by
  have hfun : (fun t : ℝ => φ (frequency (y + t • ((1 : ℝ), (0 : ℝ))))) =
      fun t => φ (y.2 / (y.1 + t + y.2)) := by
    funext t
    simp only [frequency, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero]
  have hin : HasDerivAt (fun s : ℝ => y.2 / (y.1 + s + y.2)) (-(y.2 / (y.1 + y.2) ^ 2)) 0 := by
    simpa using hasDerivAt_div_fst y.1 y.2 0 (by simpa using hy)
  have hd : HasDerivAt φ (deriv φ (y.2 / (y.1 + y.2))) (y.2 / (y.1 + 0 + y.2)) := by
    rw [add_zero]
    exact (hφ _).hasDerivAt
  rw [lineDeriv, hfun]
  exact (hd.comp (0 : ℝ) hin).deriv

-- The derivative along `(0, 1)` of `φ` of the frequency.
private theorem lineDeriv_snd {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) (y : ℝ × ℝ)
    (hy : y.1 + y.2 ≠ 0) :
    lineDeriv ℝ (fun x => φ (frequency x)) y (0, 1) =
      deriv φ (y.2 / (y.1 + y.2)) * (y.1 / (y.1 + y.2) ^ 2) := by
  have hfun : (fun t : ℝ => φ (frequency (y + t • ((0 : ℝ), (1 : ℝ))))) =
      fun t => φ ((y.2 + t) / (y.1 + (y.2 + t))) := by
    funext t
    simp only [frequency, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
      mul_one, mul_zero, add_zero]
  have hin : HasDerivAt (fun s : ℝ => (y.2 + s) / (y.1 + (y.2 + s))) (y.1 / (y.1 + y.2) ^ 2) 0 := by
    simpa using hasDerivAt_div_snd y.1 y.2 0 (by simpa using hy)
  have hd : HasDerivAt φ (deriv φ (y.2 / (y.1 + y.2))) ((y.2 + 0) / (y.1 + (y.2 + 0))) := by
    rw [add_zero]
    exact (hφ _).hasDerivAt
  rw [lineDeriv, hfun]
  exact (hd.comp (0 : ℝ) hin).deriv

-- The second derivative along `(1, 0)` of `φ` of the frequency.
private theorem lineDeriv_lineDeriv_fst {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ × ℝ)
    (hy : y.1 + y.2 ≠ 0) :
    lineDeriv ℝ (fun x => lineDeriv ℝ (fun x => φ (frequency x)) x (1, 0)) y (1, 0) =
      deriv (deriv φ) (y.2 / (y.1 + y.2)) * (y.2 / (y.1 + y.2) ^ 2) ^ 2 +
        deriv φ (y.2 / (y.1 + y.2)) * (2 * y.2 / (y.1 + y.2) ^ 3) := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hev : (fun t : ℝ => lineDeriv ℝ (fun x => φ (frequency x))
      (y + t • ((1 : ℝ), (0 : ℝ))) (1, 0)) =ᶠ[𝓝 0]
      fun t => deriv φ (y.2 / (y.1 + t + y.2)) * (-(y.2 / (y.1 + t + y.2) ^ 2)) := by
    have hcont : ContinuousAt (fun t : ℝ => y.1 + t + y.2) 0 := by fun_prop
    filter_upwards [hcont.eventually_ne (by simpa using hy)] with t ht
    have hpt : y + t • ((1 : ℝ), (0 : ℝ)) = (y.1 + t, y.2) := by
      ext <;> simp
    rw [hpt, lineDeriv_fst hd1 (y.1 + t, y.2) ht]
  have hu : HasDerivAt (fun s : ℝ => y.2 / (y.1 + s + y.2)) (-(y.2 / (y.1 + y.2) ^ 2)) 0 := by
    simpa using hasDerivAt_div_fst y.1 y.2 0 (by simpa using hy)
  have hdd : HasDerivAt (deriv φ) (deriv (deriv φ) (y.2 / (y.1 + y.2)))
      (y.2 / (y.1 + 0 + y.2)) := by
    rw [add_zero]
    exact (hd2 _).hasDerivAt
  have hv : HasDerivAt (fun s : ℝ => y.1 + s + y.2) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add y.1).add_const y.2
  have h2 : HasDerivAt (fun s : ℝ => -(y.2 / (y.1 + s + y.2) ^ 2))
      (2 * y.2 / (y.1 + y.2) ^ 3) 0 := by
    have := (hasDerivAt_div_sq y.2 hv (by simpa using hy)).neg
    simp only [add_zero, mul_one, neg_neg] at this
    exact this
  have h1 := hdd.comp (0 : ℝ) hu
  have h3 : HasDerivAt
      (fun t : ℝ => deriv φ (y.2 / (y.1 + t + y.2)) * -(y.2 / (y.1 + t + y.2) ^ 2))
      (deriv (deriv φ) (y.2 / (y.1 + y.2)) * (-(y.2 / (y.1 + y.2) ^ 2)) *
          -(y.2 / (y.1 + 0 + y.2) ^ 2) +
        deriv φ (y.2 / (y.1 + 0 + y.2)) * (2 * y.2 / (y.1 + y.2) ^ 3)) 0 :=
    h1.mul h2
  rw [lineDeriv, hev.deriv_eq, h3.deriv]
  simp only [add_zero]
  ring

-- The second derivative along `(0, 1)` of `φ` of the frequency.
private theorem lineDeriv_lineDeriv_snd {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) (y : ℝ × ℝ)
    (hy : y.1 + y.2 ≠ 0) :
    lineDeriv ℝ (fun x => lineDeriv ℝ (fun x => φ (frequency x)) x (0, 1)) y (0, 1) =
      deriv (deriv φ) (y.2 / (y.1 + y.2)) * (y.1 / (y.1 + y.2) ^ 2) ^ 2 +
        deriv φ (y.2 / (y.1 + y.2)) * (-(2 * y.1 / (y.1 + y.2) ^ 3)) := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hd2 : Differentiable ℝ (deriv φ) := hφ.differentiable_deriv_two
  have hev : (fun t : ℝ => lineDeriv ℝ (fun x => φ (frequency x))
      (y + t • ((0 : ℝ), (1 : ℝ))) (0, 1)) =ᶠ[𝓝 0]
      fun t => deriv φ ((y.2 + t) / (y.1 + (y.2 + t))) * (y.1 / (y.1 + (y.2 + t)) ^ 2) := by
    have hcont : ContinuousAt (fun t : ℝ => y.1 + (y.2 + t)) 0 := by fun_prop
    filter_upwards [hcont.eventually_ne (by simpa using hy)] with t ht
    have hpt : y + t • ((0 : ℝ), (1 : ℝ)) = (y.1, y.2 + t) := by
      ext <;> simp
    rw [hpt, lineDeriv_snd hd1 (y.1, y.2 + t) ht]
  have hu : HasDerivAt (fun s : ℝ => (y.2 + s) / (y.1 + (y.2 + s))) (y.1 / (y.1 + y.2) ^ 2) 0 := by
    simpa using hasDerivAt_div_snd y.1 y.2 0 (by simpa using hy)
  have hdd : HasDerivAt (deriv φ) (deriv (deriv φ) (y.2 / (y.1 + y.2)))
      ((y.2 + 0) / (y.1 + (y.2 + 0))) := by
    rw [add_zero]
    exact (hd2 _).hasDerivAt
  have hv : HasDerivAt (fun s : ℝ => y.1 + (y.2 + s)) 1 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_add y.2).const_add y.1
  have h2 : HasDerivAt (fun s : ℝ => y.1 / (y.1 + (y.2 + s)) ^ 2)
      (-(2 * y.1 / (y.1 + y.2) ^ 3)) 0 := by
    have := hasDerivAt_div_sq y.1 hv (by simpa using hy)
    simp only [add_zero, mul_one] at this
    exact this
  have h1 := hdd.comp (0 : ℝ) hu
  have h3 : HasDerivAt
      (fun t : ℝ => deriv φ ((y.2 + t) / (y.1 + (y.2 + t))) * (y.1 / (y.1 + (y.2 + t)) ^ 2))
      (deriv (deriv φ) (y.2 / (y.1 + y.2)) * (y.1 / (y.1 + y.2) ^ 2) *
          (y.1 / (y.1 + (y.2 + 0)) ^ 2) +
        deriv φ ((y.2 + 0) / (y.1 + (y.2 + 0))) * (-(2 * y.1 / (y.1 + y.2) ^ 3))) 0 :=
    h1.mul h2
  rw [lineDeriv, hev.deriv_eq, h3.deriv]
  simp only [add_zero]
  ring

/-- **The drift of order `K` does not move the frequency.** For a differentiable `φ`,
`fastDrift m` vanishes on `x ↦ φ (frequency x)` at every `x` with `x₊ + x₋ ≠ 0`. -/
theorem fastDrift_frequency (m : ℝ) {φ : ℝ → ℝ} (hφ : Differentiable ℝ φ) {x : ℝ × ℝ}
    (hx : x.1 + x.2 ≠ 0) : fastDrift m (fun y => φ (frequency y)) x = 0 := by
  rw [fastDrift, lineDeriv_fst hφ x hx, lineDeriv_snd hφ x hx]
  ring

/-- **Katzenberger's computation for the frequency** (Dai Pra and Kern 2026, end of the proof of
Theorem 2). For a `C²` function `φ`, the operator of order `1` (`slowGenerator`) applied to
`x ↦ φ (frequency x)`, at the point `(1 - w, w)` of the line `x₊ + x₋ = 1`, is the
Gillespie–Wright–Fisher generator applied to `φ` at `w`, whose squared noise coefficient is
`(m + vp w + vm (1 - w)) w (1 - w)`. -/
theorem slowGenerator_comp_frequency (m sp sm vp vm θp θm : ℝ) {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ)
    (w : ℝ) :
    slowGenerator m sp sm vp vm θp θm (fun x => φ (frequency x)) (1 - w, w) =
      gillespieWrightFisherGenerator m sp sm vp vm θp θm φ w := by
  have hd1 : Differentiable ℝ φ := hφ.differentiable (by norm_num)
  have hy : (1 - w, w).1 + (1 - w, w).2 ≠ 0 := by simp
  rw [slowGenerator, lineDeriv_fst hd1 _ hy, lineDeriv_snd hd1 _ hy,
    lineDeriv_lineDeriv_fst hφ _ hy, lineDeriv_lineDeriv_snd hφ _ hy,
    gillespieWrightFisherGenerator]
  simp only [sub_add_cancel, one_pow, div_one]
  ring

/-! ### Moment duality -/

/-- The generator of the **branching–coalescing chain with killing** on `ℕ` with coalescence rate
`c`, killing rate `θ` and branching rate `σ`: for `f : ℕ → ℝ` and `n : ℕ`,
`L f (n) = (c C(n, 2) + θ n) (f (n - 1) - f n) + σ n (f (n + 1) - f n)`, the generator of the
chain that jumps from `n` to `n - 1` at rate `c C(n, 2) + θ n` and to `n + 1` at rate `σ n` when
these rates are nonnegative. -/
noncomputable def dualGenerator (c θ σ : ℝ) (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  (c * n.choose 2 + θ * n) * (f (n - 1) - f n) + σ * n * (f (n + 1) - f n)

-- The derivative of `y ↦ y ^ n`, as a function.
private theorem deriv_pow_fun (n : ℕ) :
    deriv (fun y : ℝ => y ^ n) = fun y => (n : ℝ) * y ^ (n - 1) := by
  funext y
  simp

/-- **Moment duality at the level of generators**, without mutation from `-` to `+`. The
Gillespie–Wright–Fisher generator with `θm = 0` maps `y ↦ y ^ n` to
`dualGenerator (m + vm) θp ((sp - vp) - (sm - vm)) (k ↦ w ^ k) n`
`    + (vm - vp) C(n, 2) (w ^ (n + 1) - w ^ n)`. -/
theorem gillespieWrightFisherGenerator_pow (m sp sm vp vm θp : ℝ) (n : ℕ) (w : ℝ) :
    gillespieWrightFisherGenerator m sp sm vp vm θp 0 (fun y => y ^ n) w =
      dualGenerator (m + vm) θp ((sp - vp) - (sm - vm)) (fun k => w ^ k) n +
        (vm - vp) * n.choose 2 * (w ^ (n + 1) - w ^ n) := by
  rw [gillespieWrightFisherGenerator, dualGenerator, deriv_pow_fun]
  rcases n with _ | _ | k
  · simp
  · simp
    ring
  · have hd : deriv (fun y : ℝ => ((k + 2 : ℕ) : ℝ) * y ^ (k + 2 - 1)) w =
        ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) * w ^ k) := by
      have : (fun y : ℝ => ((k + 2 : ℕ) : ℝ) * y ^ (k + 2 - 1)) =
          fun y => ((k + 2 : ℕ) : ℝ) * y ^ (k + 1) := by
        funext y
        simp
      rw [this]
      simp
    rw [hd, Nat.cast_choose_two]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one, pow_succ]
    ring

/-- **Moment duality at the level of generators with equal offspring variances.** With
`vp = vm = v` and `θm = 0`, the Gillespie–Wright–Fisher generator maps `y ↦ y ^ n` to the generator
`dualGenerator (m + v) θp (sp - sm)` applied to `k ↦ w ^ k` at `n`; when `m + v ≥ 0`, `θp ≥ 0` and
`sp ≥ sm`, it is the generator of the chain that jumps from `n` to `n - 1` at rate
`(m + v) C(n, 2) + θp n` and to `n + 1` at rate `(sp - sm) n`. -/
theorem gillespieWrightFisherGenerator_pow_eq_dualGenerator (m sp sm v θp : ℝ) (n : ℕ) (w : ℝ) :
    gillespieWrightFisherGenerator m sp sm v v θp 0 (fun y => y ^ n) w =
      dualGenerator (m + v) θp (sp - sm) (fun k => w ^ k) n := by
  rw [gillespieWrightFisherGenerator_pow, sub_self, zero_mul, zero_mul, add_zero]
  congr 1
  ring

end MathlibExt.Probability.LogisticBranching

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.WrightFisher
public import MathlibExt.Analysis.Calculus.HigherPartials
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.ContinuousMap.Bounded.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Sweeps of a strongly beneficial allele across colonies

This file sets up the model of Greven, Pfaffelhuber, Pokalyuk and Wakolbinger for the
fixation time of a beneficial allele in a population subdivided into `d` colonies, and proves
its algebraic and combinatorial parts.

The frequencies `X = (X_1, …, X_d) ∈ [0, 1]^d` of the beneficial allele solve the interacting
Wright–Fisher diffusions (2.1) with selection coefficient `α`, migration coefficient `μ`,
backward migration rates `b(i, j)` and relative colony sizes `ρ_i`. The diffusion is encoded
by its martingale problem (`IsDiffusionSolution`) with the generator `wfGenerator`, whose
partial derivatives are `MetaMathlibExt.partialDeriv`, derivatives along coordinate axes.
Conditioning on fixation replaces the selection drift by `α x_i (1 - x_i) coth(α ∑_j x_j ρ_j)`
(`conditionedDrift`, system (2.5)).

## Main definitions

* `IsMigrationModel b ρ`: nonnegative off-diagonal rates `b`, irreducible, with positive
  equilibrium weights `ρ` summing to `1`; `forwardRate b ρ` is `a(i, j) = ρ_j b(j, i) / ρ_i`.
* `drift`, `conditionedDrift`, `wfGenerator`: the drifts of (2.1) and (2.5) and the generator.
* `fixationProbability α ρ x`: `(1 - e^{-2α ∑ x_i ρ_i}) / (1 - e^{-2α})`, built on Kimura's
  one-colony formula `kimuraFixation`.
* `IsDiffusionSolution`, `fixationTime`, `IsEntranceLaw`, `IsFounderLimit`, `IsFounderSolution`:
  solutions of the martingale problem, the fixation time, entrance laws from `0`, limits of
  solutions started at `ε e_ι`, and the solution with founder in colony `ι`.
* `asgGenerator`, `dualityFunction`, `IsASGCountingProcess`: the counting process of the
  structured ancestral selection graph with rates (3.7) and the moment-duality function (3.1).
* `markedGenerator`, `IsMarkedASGProcess`, `markedHitTime`: the bivariate process
  `(L, M)` of Proposition 3.1 and its hitting time `T`.
* `reachSet`, `percolationSteps`, `deterministicEpidemic`, `deterministicEpidemicTime`: the
  deterministic epidemic `𝓘^{ι,γ}` of Definition 2.5.1.
* `cumulativeHazard`, `infectionUpdate`, `epidemicTimes`, `epidemicState`, `randomEpidemicTime`:
  the random epidemic `𝓙^ι` of Definition 2.5.2, built from exponential clocks.

## Main results

* `IsMigrationModel.forwardRate`, `forwardRate_forwardRate`, `rho_mul_forwardRate`: for a
  migration model, the forward rates form a migration model with the same weights, the forward
  rates of the forward rates are the backward rates, and `ρ_i a(i, j) = ρ_j b(j, i)`.
* `wfGenerator_fixationProbability`: for a migration model, the fixation probability (2.4)
  solves the backward equation `L h = 0` everywhere.
* `drift_add_hTransform`: for `α ≠ 0`, nonzero weights and `∑ x_j ρ_j ≠ 0`, the Doob
  `h`-transform drift `m_i + (x_i (1 - x_i) / ρ_i) ∂_i h / h`, with `m_i` the `i`-th drift of
  (2.1) and `h` the fixation probability, equals the drift of (2.5).
* `wfGenerator_dualityFunction`: the generator of (2.1) applied to `x ↦ ∏ (1 - x_i)^{k_i}`
  equals the generator of the ancestral selection graph applied in `k`, the identity behind the
  moment duality (3.2).
* `markedGenerator_fst`: on functions of its first component `L`, the process of
  Proposition 3.1 has the generator of the counting process of the ancestral selection graph
  with the forward rates.
* `deterministicEpidemicTime_eq`: for an irreducible graph and `γ ≤ 1`,
  `S_{𝓘^{ι,γ}} = (1 - γ) Δ_ι`.
* `infectionUpdate_epidemicTimes`, `eq_epidemicTimes`: the infection times of the random epidemic
  exist and are unique; `randomEpidemicTime_eq`: `S_{𝓙^ι}` is one time unit after the last
  infection.

## References

* A. Greven, P. Pfaffelhuber, C. Pokalyuk, A. Wakolbinger, *The fixation time of a strongly
  beneficial allele in a structured population*, Electron. J. Probab. 21 (2016),
  doi:10.1214/16-EJP3355; arXiv:1402.1769. Numbering of the arXiv version: Section 2,
  equations (2.1)–(2.5), Definition 2.2, Theorem 1, Definition 2.5, Theorem 2; Section 3,
  equations (3.1)–(3.4) and (3.7), Proposition 3.1.
* T. Nagylaki, *Geographical invariance in population genetics*, J. Theor. Biol. 99 (1982)
  159–172 (the fixation probability (2.4)).
-/

@[expose] public section

namespace Domains.Biology.PopulationGenetics.StructuredSweep

open MeasureTheory Filter Topology Set
open scoped NNReal ENNReal

open MathlibExt.Biology.PopulationGenetics.Diffusion (kimuraFixation kimuraSlope
  hasDerivAt_kimuraFixation one_sub_exp_ne_zero)
open MetaMathlibExt (partialDeriv)

variable {d : ℕ}

/-! ### Migration rates -/

/-- **Forward migration rates.** From backward migration rates `b` and colony weights `ρ`:
`a(i, j) = ρ_j b(j, i) / ρ_i` (equation (2.2)).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.2). -/
noncomputable def forwardRate (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (i j : Fin d) : ℝ :=
  ρ j * b j i / ρ i

/-- **Migration model.** Backward migration rates `b` with relative colony sizes `ρ`: the
off-diagonal rates are nonnegative; every colony reaches every colony along a chain of distinct
colonies with positive rates (irreducibility); the weights are positive and sum to `1`; and
`∑_i ρ_i b(i, j) = ρ_j ∑_k b(j, k)` for every `j` (equilibrium; sums run over all colonies).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Section 2. -/
structure IsMigrationModel (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) : Prop where
  nonneg : ∀ i j, i ≠ j → 0 ≤ b i j
  irreducible : ∀ i j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < b k l) i j
  rho_pos : ∀ i, 0 < ρ i
  sum_rho : ∑ i, ρ i = 1
  balance : ∀ j, ∑ i, ρ i * b i j = ρ j * ∑ k, b j k

/-- **Gene flow identity.** For a nonzero weight `ρ_i`, `ρ_i a(i, j) = ρ_j b(j, i)` where `a`
is the matrix of forward rates.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Section 2. -/
theorem rho_mul_forwardRate {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {i : Fin d}
    (hρ : ρ i ≠ 0) (j : Fin d) : ρ i * forwardRate b ρ i j = ρ j * b j i := by
  unfold forwardRate
  field_simp

/-- **Forward of forward rates.** If all weights are nonzero, the forward rates computed from
the forward rates `a` are the backward rates `b`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.2). -/
theorem forwardRate_forwardRate {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} (hρ : ∀ i, ρ i ≠ 0) :
    forwardRate (forwardRate b ρ) ρ = b := by
  funext i j
  unfold forwardRate
  have hi := hρ i
  have hj := hρ j
  field_simp

/-- **Forward rates form a migration model.** If `b` and `ρ` form a migration model, so do the
forward rates `a(i, j) = ρ_j b(j, i) / ρ_i` and the same weights `ρ`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Section 2
and Proposition 3.3. -/
theorem IsMigrationModel.forwardRate {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (h : IsMigrationModel b ρ) : IsMigrationModel (StructuredSweep.forwardRate b ρ) ρ where
  nonneg i j hij := by
    unfold StructuredSweep.forwardRate
    exact div_nonneg (mul_nonneg (h.rho_pos j).le (h.nonneg j i (Ne.symm hij))) (h.rho_pos i).le
  irreducible i j := by
    have hp : ∀ k l, (k ≠ l ∧ 0 < b k l) →
        (fun k l => k ≠ l ∧ 0 < StructuredSweep.forwardRate b ρ k l) l k := by
      intro k l ⟨hkl, hb⟩
      refine ⟨Ne.symm hkl, ?_⟩
      unfold StructuredSweep.forwardRate
      exact div_pos (mul_pos (h.rho_pos k) hb) (h.rho_pos l)
    exact Relation.ReflTransGen.mono (fun k l hkl => hp l k hkl) i j (h.irreducible j i).swap
  rho_pos := h.rho_pos
  sum_rho := h.sum_rho
  balance j := by
    have hρ : ∀ i, ρ i ≠ 0 := fun i => (h.rho_pos i).ne'
    have h1 : ∀ i, ρ i * StructuredSweep.forwardRate b ρ i j = ρ j * b j i :=
      fun i => rho_mul_forwardRate (hρ i) j
    have h2 : ∀ k, ρ j * StructuredSweep.forwardRate b ρ j k = ρ k * b k j :=
      fun k => rho_mul_forwardRate (hρ j) k
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.mul_sum,
      Finset.sum_congr rfl fun k _ => h2 k, h.balance j, Finset.mul_sum]

/-- **Migration terms cancel.** If `∑_i ρ_i b(i, j) = ρ_j ∑_k b(j, k)` for every `j`, then
`∑_i ρ_i ∑_j b(i, j) (x_j - x_i) = 0` for every `x`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, Section 2. -/
theorem sum_rho_mul_migration {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hbal : ∀ j, ∑ i, ρ i * b i j = ρ j * ∑ k, b j k) (x : Fin d → ℝ) :
    ∑ i, ρ i * ∑ j, b i j * (x j - x i) = 0 := by
  have h1 : ∑ i, ρ i * ∑ j, b i j * (x j - x i) =
      ∑ i, ∑ j, ρ i * b i j * x j - ∑ i, x i * (ρ i * ∑ j, b i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have h2 : ∑ i, ∑ j, ρ i * b i j * x j = ∑ j, x j * (ρ j * ∑ k, b j k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hbal j, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h1, h2, sub_self]

/-! ### The diffusion and its generator -/

/-- **Weighted frequency.** `∑_j x_j ρ_j` for colony weights `ρ` and frequencies `x`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.4). -/
noncomputable def weightedFreq (ρ x : Fin d → ℝ) : ℝ :=
  ∑ j, x j * ρ j

/-- **Drift of the interacting Wright–Fisher diffusions.** The `i`-th drift of (2.1):
`α x_i (1 - x_i) + μ ∑_j b(i, j) (x_j - x_i)`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.1). -/
noncomputable def drift (α μ : ℝ) (b : Fin d → Fin d → ℝ) (x : Fin d → ℝ) (i : Fin d) : ℝ :=
  α * x i * (1 - x i) + μ * ∑ j, b i j * (x j - x i)

/-- **Drift conditioned on fixation.** The `i`-th drift of (2.5):
`α x_i (1 - x_i) coth(α s) + μ ∑_j b(i, j) (x_j - x_i)` with `s = ∑_j x_j ρ_j` and
`coth(u) = (e^{2u} + 1) / (e^{2u} - 1)`; at `α s = 0` the quotient is `2 / 0 = 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.5). -/
noncomputable def conditionedDrift (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ x : Fin d → ℝ)
    (i : Fin d) : ℝ :=
  α * x i * (1 - x i) * ((Real.exp (2 * α * weightedFreq ρ x) + 1) /
      (Real.exp (2 * α * weightedFreq ρ x) - 1)) +
    μ * ∑ j, b i j * (x j - x i)

/-- **Generator of the interacting Wright–Fisher diffusions.** For a drift field `m` and colony
weights `ρ`:
`(L f)(x) = ∑_i (m(x)_i ∂_i f(x) + x_i (1 - x_i) / (2 ρ_i) ∂_i ∂_i f(x))`, where `∂_i f` is
`MetaMathlibExt.partialDeriv f i`: drift field `m` and diffusion coefficient
`x_i (1 - x_i) / ρ_i` in colony `i`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (2.1) and (2.5). -/
noncomputable def wfGenerator (m : (Fin d → ℝ) → Fin d → ℝ) (ρ : Fin d → ℝ)
    (f : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  ∑ i, (m x i * partialDeriv f i x +
    x i * (1 - x i) / (2 * ρ i) * partialDeriv (partialDeriv f i) i x)

/-- **Fixation probability.** `h(x) = (1 - e^{-2α ∑_i x_i ρ_i}) / (1 - e^{-2α})` (equation
(2.4)), written as Kimura's formula `kimuraFixation α` at the weighted frequency; for `α = 0`
it is the weighted frequency itself.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.4);
T. Nagylaki, *Geographical invariance in population genetics*, J. Theor. Biol. 99 (1982). -/
noncomputable def fixationProbability (α : ℝ) (ρ x : Fin d → ℝ) : ℝ :=
  kimuraFixation α (weightedFreq ρ x)

private theorem partialDeriv_eq_update (f : (Fin d → ℝ) → ℝ) (i : Fin d) (x : Fin d → ℝ) :
    partialDeriv f i x = deriv (fun t => f (Function.update x i t)) (x i) := by
  rw [MetaMathlibExt.partialDeriv_spec]
  have key := deriv_comp_sub_const (f := fun u : ℝ => f (x + u • Pi.single i (1 : ℝ)))
    (a := x i) (x := x i)
  rw [sub_self] at key
  rw [← key]
  congr 1
  funext t
  congr 1
  funext j
  by_cases hj : j = i
  · subst hj
    simp
  · simp [hj]

private theorem weightedFreq_update (ρ x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    weightedFreq ρ (Function.update x i t) = weightedFreq ρ x + (t - x i) * ρ i := by
  unfold weightedFreq
  have : ∀ j, Function.update x i t j * ρ j =
      x j * ρ j + if j = i then (t - x i) * ρ i else 0 := by
    intro j
    by_cases hj : j = i
    · subst hj; simp; ring
    · simp [hj]
  simp only [this, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

private theorem hasDerivAt_comp_update {g : ℝ → ℝ} {g' : ℝ → ℝ}
    (hg : ∀ s, HasDerivAt g (g' s) s) (ρ x : Fin d → ℝ) (i : Fin d) (t : ℝ) :
    HasDerivAt (fun u => g (weightedFreq ρ (Function.update x i u)))
      (g' (weightedFreq ρ (Function.update x i t)) * ρ i) t := by
  have hlin : HasDerivAt (fun u => weightedFreq ρ x + (u - x i) * ρ i) (ρ i) t := by
    simpa using ((hasDerivAt_id t).sub_const (x i)).mul_const (ρ i) |>.const_add
      (weightedFreq ρ x)
  have h := (hg _).comp t hlin
  simp only [weightedFreq_update]
  exact h

/-- **Partial derivative of the fixation probability.**
`∂_i h(x) = K e^{-2α s} ρ_i` with `s = ∑_j x_j ρ_j` and `K = kimuraSlope α`, that is
`K = 2α / (1 - e^{-2α})` for `α ≠ 0` and `K = 1` for `α = 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.4). -/
theorem partialDeriv_fixationProbability (α : ℝ) (ρ x : Fin d → ℝ) (i : Fin d) :
    partialDeriv (fixationProbability α ρ) i x =
      kimuraSlope α * Real.exp (-2 * α * weightedFreq ρ x) * ρ i := by
  rw [partialDeriv_eq_update]
  unfold fixationProbability
  have h := hasDerivAt_comp_update (hasDerivAt_kimuraFixation α) ρ x i (x i)
  rw [Function.update_eq_self] at h
  exact h.deriv

/-- **Second partial derivative of the fixation probability.**
`∂_i ∂_i h(x) = -2α K e^{-2α s} ρ_i²` with `s = ∑_j x_j ρ_j` and `K = kimuraSlope α`, that is
`K = 2α / (1 - e^{-2α})` for `α ≠ 0` and `K = 1` for `α = 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.4). -/
theorem partialDeriv_partialDeriv_fixationProbability (α : ℝ) (ρ x : Fin d → ℝ) (i : Fin d) :
    partialDeriv (partialDeriv (fixationProbability α ρ) i) i x =
      -2 * α * kimuraSlope α * Real.exp (-2 * α * weightedFreq ρ x) * ρ i ^ 2 := by
  have hfun : partialDeriv (fixationProbability α ρ) i =
      fun y => kimuraSlope α * Real.exp (-2 * α * weightedFreq ρ y) * ρ i :=
    funext fun y => partialDeriv_fixationProbability α ρ y i
  rw [hfun, partialDeriv_eq_update]
  have hg : ∀ s, HasDerivAt (fun s => kimuraSlope α * Real.exp (-2 * α * s) * ρ i)
      (kimuraSlope α * (Real.exp (-2 * α * s) * (-2 * α)) * ρ i) s := by
    intro s
    have := ((hasDerivAt_id s).const_mul (-2 * α)).exp
    simp only [id, mul_one] at this
    exact (this.const_mul (kimuraSlope α)).mul_const (ρ i)
  have h := hasDerivAt_comp_update hg ρ x i (x i)
  rw [Function.update_eq_self] at h
  rw [h.deriv]
  ring

/-- **Kolmogorov backward equation for the fixation probability.** If every weight `ρ_i` is
nonzero and `∑_i ρ_i b(i, j) = ρ_j ∑_k b(j, k)` for every `j`, then for all real `α` and `μ`
the fixation probability `h(x) = (1 - e^{-2α ∑ x_i ρ_i}) / (1 - e^{-2α})` (for `α = 0`,
`h(x) = ∑ x_i ρ_i`) satisfies `L h = 0` at every `x ∈ ℝ^d`, where `L` is the generator of (2.1)
with selection coefficient `α` and migration coefficient `μ`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (2.1) and (2.4); T. Nagylaki, J. Theor. Biol. 99 (1982). -/
theorem wfGenerator_fixationProbability {b : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ}
    (hρ : ∀ i, ρ i ≠ 0) (hbal : ∀ j, ∑ i, ρ i * b i j = ρ j * ∑ k, b j k) (α μ : ℝ)
    (x : Fin d → ℝ) :
    wfGenerator (drift α μ b) ρ (fixationProbability α ρ) x = 0 := by
  unfold wfGenerator
  simp only [partialDeriv_fixationProbability, partialDeriv_partialDeriv_fixationProbability]
  set E := kimuraSlope α * Real.exp (-2 * α * weightedFreq ρ x)
  have hterm : ∀ i, drift α μ b x i * (E * ρ i) +
      x i * (1 - x i) / (2 * ρ i) * (-2 * α * kimuraSlope α *
        Real.exp (-2 * α * weightedFreq ρ x) * ρ i ^ 2) =
      E * (μ * (ρ i * ∑ j, b i j * (x j - x i))) := by
    intro i
    have := hρ i
    simp only [E, drift]
    field_simp
    ring
  rw [Finset.sum_congr rfl fun i _ => hterm i, ← Finset.mul_sum, ← Finset.mul_sum,
    sum_rho_mul_migration hbal, mul_zero, mul_zero]

/-- **Doob `h`-transform drift of the fixation probability.** For `α ≠ 0`, nonzero weights and
`s = ∑_j x_j ρ_j ≠ 0`, the Doob `h`-transform of the drift of (2.1) by the fixation probability
`h`, namely `m_i(x) + (x_i (1 - x_i) / ρ_i) ∂_i h(x) / h(x)` with `m_i(x)` the `i`-th drift of
(2.1), equals the drift of (2.5), `α x_i (1 - x_i) coth(α s) + μ ∑_j b(i, j) (x_j - x_i)`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (2.4) and (2.5). -/
theorem drift_add_hTransform {α : ℝ} (hα : α ≠ 0) (μ : ℝ) (b : Fin d → Fin d → ℝ)
    {ρ x : Fin d → ℝ} (hρ : ∀ i, ρ i ≠ 0) (hs : weightedFreq ρ x ≠ 0) (i : Fin d) :
    drift α μ b x i + x i * (1 - x i) / ρ i *
        (partialDeriv (fixationProbability α ρ) i x / fixationProbability α ρ x) =
      conditionedDrift α μ b ρ x i := by
  rw [partialDeriv_fixationProbability]
  unfold fixationProbability conditionedDrift drift kimuraFixation kimuraSlope
  simp only [hα, ↓reduceIte]
  set s := weightedFreq ρ x
  have hE : Real.exp (-2 * α * s) = (Real.exp (2 * α * s))⁻¹ := by
    rw [← Real.exp_neg]; ring_nf
  have hne : Real.exp (2 * α * s) - 1 ≠ 0 := by
    intro h
    have h1 : Real.exp (2 * α * s) = 1 := by linarith
    rw [Real.exp_eq_one_iff] at h1
    have : α * s ≠ 0 := mul_ne_zero hα hs
    exact this (by linarith)
  have hD := one_sub_exp_ne_zero hα
  have hpos := Real.exp_pos (2 * α * s)
  have hρi := hρ i
  rw [hE]
  generalize Real.exp (2 * α * s) = e at hne hpos ⊢
  generalize 1 - Real.exp (-2 * α) = D at hD ⊢
  have he0 : e ≠ 0 := hpos.ne'
  have h1 : 1 - e⁻¹ = (e - 1) / e := by field_simp
  rw [h1]
  field_simp
  ring

/-! ### The ancestral selection graph and moment duality -/

/-- **Generator of the ancestral selection graph.** The counting process `K ∈ ℕ^d` of the
structured ancestral selection graph with migration kernel `b` jumps from `k` to `k + e_i` at rate
`α k_i` (branching), to `k - e_i` at rate `C(k_i, 2) / ρ_i` (coalescence) and to `k - e_i + e_j`
at rate `μ b(i, j) k_i` (migration), as in (3.7). The generator `Q` sends `F` to the function
whose value at `k` is the sum over colonies `i` of `α k_i (F(k + e_i) - F(k))`, of
`C(k_i, 2) / ρ_i (F(k - e_i) - F(k))` and of `∑_j μ b(i, j) k_i (F(k - e_i + e_j) - F(k))`, with
truncated subtraction in `ℕ^d` and the sum over all `j`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (3.7). -/
noncomputable def asgGenerator (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (F : (Fin d → ℕ) → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∑ i, (α * k i * (F (k + Pi.single i 1) - F k) +
    ((k i).choose 2 : ℝ) / ρ i * (F (k - Pi.single i 1) - F k) +
    ∑ j, μ * b i j * k i * (F (k - Pi.single i 1 + Pi.single j 1) - F k))

/-- **Moment-duality function.** `H(x, k) = (1 - x)^k = ∏_i (1 - x_i)^{k_i}` (equation (3.1)).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (3.1). -/
noncomputable def dualityFunction (x : Fin d → ℝ) (k : Fin d → ℕ) : ℝ :=
  ∏ l, (1 - x l) ^ k l

private noncomputable def restProd (x : Fin d → ℝ) (k : Fin d → ℕ) (i : Fin d) : ℝ :=
  ∏ l ∈ Finset.univ.erase i, (1 - x l) ^ k l

private theorem dualityFunction_eq_mul (x : Fin d → ℝ) {k k' : Fin d → ℕ} (i : Fin d)
    (h : ∀ l, l ≠ i → k' l = k l) :
    dualityFunction x k' = (1 - x i) ^ k' i * restProd x k i := by
  unfold dualityFunction restProd
  rw [← Finset.mul_prod_erase Finset.univ (fun l => (1 - x l) ^ k' l) (Finset.mem_univ i)]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by rw [h l (Finset.ne_of_mem_erase hl)]

private theorem dualityFunction_update (y : Fin d → ℝ) (k : Fin d → ℕ) (i : Fin d) (t : ℝ) :
    dualityFunction (Function.update y i t) k = (1 - t) ^ k i * restProd y k i := by
  unfold dualityFunction restProd
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private theorem restProd_update (x : Fin d → ℝ) (k : Fin d → ℕ) (i : Fin d) (t : ℝ) :
    restProd (Function.update x i t) k i = restProd x k i :=
  Finset.prod_congr rfl fun l hl => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

private theorem restProd_add_single (x : Fin d → ℝ) (k : Fin d → ℕ) {i j : Fin d}
    (hji : j ≠ i) : restProd x (k + Pi.single j 1) i = (1 - x j) * restProd x k i := by
  unfold restProd
  have hj : j ∈ Finset.univ.erase i := Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩
  rw [← Finset.mul_prod_erase _ _ hj, ← Finset.mul_prod_erase _ (fun l => (1 - x l) ^ k l) hj]
  have hrest : ∏ l ∈ (Finset.univ.erase i).erase j,
      (1 - x l) ^ ((k + Pi.single j 1 : Fin d → ℕ) l) =
      ∏ l ∈ (Finset.univ.erase i).erase j, (1 - x l) ^ k l :=
    Finset.prod_congr rfl fun l hl => by simp [Finset.ne_of_mem_erase hl]
  rw [hrest]
  simp only [Pi.add_apply, Pi.single_eq_same, pow_succ]
  ring

private theorem partialDeriv_dualityFunction (k : Fin d → ℕ) (i : Fin d) (y : Fin d → ℝ) :
    partialDeriv (fun z => dualityFunction z k) i y =
      -(k i : ℝ) * (1 - y i) ^ (k i - 1) * restProd y k i := by
  rw [partialDeriv_eq_update]
  simp_rw [dualityFunction_update]
  have h := (((hasDerivAt_id (y i)).const_sub 1).pow (k i)).mul_const (restProd y k i)
  simp only [id, Pi.pow_apply] at h
  rw [h.deriv]
  ring

private theorem partialDeriv_partialDeriv_dualityFunction (k : Fin d → ℕ) (i : Fin d)
    (x : Fin d → ℝ) :
    partialDeriv (partialDeriv (fun z => dualityFunction z k) i) i x =
      (k i : ℝ) * ((k i - 1 : ℕ) : ℝ) * (1 - x i) ^ (k i - 1 - 1) * restProd x k i := by
  have hfun : partialDeriv (fun z => dualityFunction z k) i = fun y =>
      -(k i : ℝ) * (1 - y i) ^ (k i - 1) * restProd y k i :=
    funext fun y => partialDeriv_dualityFunction k i y
  rw [hfun, partialDeriv_eq_update]
  simp only [restProd_update, Function.update_self]
  have h := ((((hasDerivAt_id (x i)).const_sub 1).pow (k i - 1)).const_mul
    (-(k i : ℝ))).mul_const (restProd x k i)
  simp only [id, Pi.pow_apply] at h
  rw [h.deriv]
  ring

private theorem duality_term (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ x : Fin d → ℝ)
    (k : Fin d → ℕ) (i : Fin d) :
    drift α μ b x i * partialDeriv (fun z => dualityFunction z k) i x +
        x i * (1 - x i) / (2 * ρ i) *
          partialDeriv (partialDeriv (fun z => dualityFunction z k) i) i x =
      α * k i * (dualityFunction x (k + Pi.single i 1) - dualityFunction x k) +
        ((k i).choose 2 : ℝ) / ρ i * (dualityFunction x (k - Pi.single i 1) - dualityFunction x k) +
        ∑ j, μ * b i j * k i *
          (dualityFunction x (k - Pi.single i 1 + Pi.single j 1) - dualityFunction x k) := by
  have hk : dualityFunction x k = (1 - x i) ^ k i * restProd x k i :=
    dualityFunction_eq_mul x i fun _ _ => rfl
  have hk1 : dualityFunction x (k + Pi.single i 1) = (1 - x i) ^ (k i + 1) * restProd x k i := by
    rw [dualityFunction_eq_mul x i (k := k) fun l hl => by simp [hl]]
    simp
  have hkm : dualityFunction x (k - Pi.single i 1) = (1 - x i) ^ (k i - 1) * restProd x k i := by
    rw [dualityFunction_eq_mul x i (k := k) fun l hl => by simp [hl]]
    simp
  have hmigj : ∀ j, μ * b i j * k i *
      (dualityFunction x (k - Pi.single i 1 + Pi.single j 1) - dualityFunction x k) =
      μ * b i j * k i *
        ((1 - x i) ^ (k i - 1) * (1 - x j) * restProd x k i -
          (1 - x i) ^ k i * restProd x k i) := by
    intro j
    rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
    · simp [h0]
    by_cases hji : j = i
    · subst hji
      have hkk : k - Pi.single j 1 + Pi.single j 1 = k := by
        funext l
        by_cases hl : l = j
        · subst hl
          simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
          omega
        · simp [hl]
      rw [hkk, hk]
      obtain ⟨m, hm⟩ : ∃ m, k j = m + 1 := ⟨k j - 1, by omega⟩
      rw [hm, Nat.add_sub_cancel, pow_succ]
    · have hshift : dualityFunction x (k - Pi.single i 1 + Pi.single j 1) =
          (1 - x i) ^ (k i - 1) * ((1 - x j) * restProd x k i) := by
        rw [dualityFunction_eq_mul x i (k := k + Pi.single j 1) fun l hl => by simp [hl],
          restProd_add_single x k hji]
        simp [Ne.symm hji]
      rw [hshift, hk]
      ring
  rw [partialDeriv_dualityFunction, partialDeriv_partialDeriv_dualityFunction,
    Finset.sum_congr rfl fun j _ => hmigj j, hk1, hkm, hk]
  have hmig : (μ * ∑ j, b i j * (x j - x i)) *
      (-(k i : ℝ) * (1 - x i) ^ (k i - 1) * restProd x k i) =
      ∑ j, μ * b i j * k i *
        ((1 - x i) ^ (k i - 1) * (1 - x j) * restProd x k i -
          (1 - x i) ^ k i * restProd x k i) := by
    rcases Nat.eq_zero_or_pos (k i) with h0 | hpos
    · simp [h0]
    obtain ⟨m, hm⟩ : ∃ m, k i = m + 1 := ⟨k i - 1, by omega⟩
    rw [hm, Nat.add_sub_cancel, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [pow_succ]
    push_cast
    ring
  unfold drift
  rw [add_mul, hmig]
  rcases Nat.lt_or_ge (k i) 2 with h2 | h2
  · interval_cases hki : k i
    · simp
    · simp
      ring
  · obtain ⟨m, hm⟩ : ∃ m, k i = m + 2 := ⟨k i - 2, by omega⟩
    rw [hm, Nat.cast_choose_two]
    simp only [show m + 2 - 1 = m + 1 by omega, show m + 1 - 1 = m by omega, pow_succ]
    push_cast
    ring

/-- **Generator identity behind the moment duality (3.2).** For every `x ∈ ℝ^d` and
`k ∈ ℕ^d`, the generator of (2.1) (drift `α x_i (1 - x_i) + μ ∑_j b(i, j) (x_j - x_i)`,
diffusion coefficient `x_i (1 - x_i) / ρ_i`) applied to `x ↦ ∏_i (1 - x_i)^{k_i}` equals the
generator of the ancestral selection graph with rates (3.7) applied to `k ↦ ∏_i (1 - x_i)^{k_i}`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (3.1), (3.2) and (3.7). -/
theorem wfGenerator_dualityFunction (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ x : Fin d → ℝ)
    (k : Fin d → ℕ) :
    wfGenerator (drift α μ b) ρ (fun z => dualityFunction z k) x =
      asgGenerator α μ b ρ (dualityFunction x) k := by
  unfold wfGenerator asgGenerator
  exact Finset.sum_congr rfl fun i _ => duality_term α μ b ρ x k i

/-- **Generator of the marked ancestral selection graph.** The process `(L, M)` of
Proposition 3.1 on pairs `(ℓ, m)` of vectors in `ℕ^d`, with migration kernel `a`, jumps from
`(ℓ, m)` to `(ℓ + e_i, m + e_i)` at rate `α m_i`, to `(ℓ + e_i, m)` at rate `α (ℓ_i - m_i)`, to
`(ℓ - e_i, m - e_i)` at rate `C(m_i, 2) / ρ_i`, to `(ℓ - e_i, m)` at rate
`(ℓ_i - m_i) m_i / ρ_i + C(ℓ_i - m_i, 2) / ρ_i`, to `(ℓ - e_i + e_j, m - e_i + e_j)` at rate
`μ a(i, j) m_i` and to `(ℓ - e_i + e_j, m)` at rate `μ a(i, j) (ℓ_i - m_i)`; `markedGenerator`
is the corresponding generator, with truncated subtraction in `ℕ` and `ℕ^d` and migration sums
over all `j`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Proposition 3.1. -/
noncomputable def markedGenerator (α μ : ℝ) (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (F : (Fin d → ℕ) × (Fin d → ℕ) → ℝ) (z : (Fin d → ℕ) × (Fin d → ℕ)) : ℝ :=
  ∑ i, (α * z.2 i * (F (z.1 + Pi.single i 1, z.2 + Pi.single i 1) - F z) +
    α * ((z.1 i - z.2 i : ℕ) : ℝ) * (F (z.1 + Pi.single i 1, z.2) - F z) +
    ((z.2 i).choose 2 : ℝ) / ρ i * (F (z.1 - Pi.single i 1, z.2 - Pi.single i 1) - F z) +
    (((z.1 i - z.2 i : ℕ) : ℝ) * z.2 i / ρ i + ((z.1 i - z.2 i).choose 2 : ℝ) / ρ i) *
      (F (z.1 - Pi.single i 1, z.2) - F z) +
    ∑ j, μ * a i j * z.2 i *
      (F (z.1 - Pi.single i 1 + Pi.single j 1, z.2 - Pi.single i 1 + Pi.single j 1) - F z) +
    ∑ j, μ * a i j * ((z.1 i - z.2 i : ℕ) : ℝ) *
      (F (z.1 - Pi.single i 1 + Pi.single j 1, z.2) - F z))

/-- **All particles of the marked graph form the ancestral selection graph.** If `m ≤ ℓ`
coordinatewise, the generator of the process `(L, M)` of Proposition 3.1 applied to a function
of `ℓ` alone equals the generator of the ancestral selection graph with the same migration kernel
`a` applied to that function at `ℓ`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Proposition 3.1 and eq. (3.7). -/
theorem markedGenerator_fst (α μ : ℝ) (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (F : (Fin d → ℕ) → ℝ) {ℓ m : Fin d → ℕ} (hm : m ≤ ℓ) :
    markedGenerator α μ a ρ (fun z => F z.1) (ℓ, m) = asgGenerator α μ a ρ F ℓ := by
  unfold markedGenerator asgGenerator
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only
  have hmi : m i ≤ ℓ i := hm i
  obtain ⟨r, hr⟩ : ∃ r, ℓ i = m i + r := ⟨ℓ i - m i, by omega⟩
  have hsub : ℓ i - m i = r := by omega
  rw [hsub, hr]
  have hchoose : (((m i + r).choose 2 : ℕ) : ℝ) =
      ((m i).choose 2 : ℝ) + r * m i + (r.choose 2 : ℝ) := by
    rw [Nat.cast_choose_two, Nat.cast_choose_two, Nat.cast_choose_two]
    push_cast
    ring
  rw [hchoose]
  have hs : ∑ j, μ * a i j * (m i : ℝ) * (F (ℓ - Pi.single i 1 + Pi.single j 1) - F ℓ) +
      ∑ j, μ * a i j * (r : ℝ) * (F (ℓ - Pi.single i 1 + Pi.single j 1) - F ℓ) =
      ∑ j, μ * a i j * ((m i : ℝ) + r) * (F (ℓ - Pi.single i 1 + Pi.single j 1) - F ℓ) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  push_cast
  linear_combination hs

/-! ### The two auxiliary epidemic processes -/

/-- **Stepwise percolation.** The colonies reached after `n` steps from `ι` in the graph with
an edge `k → j` when `k ≠ j` and `a(k, j) > 0`: `R_0 = {ι}` and
`R_{n+1} = R_n ∪ {j | ∃ k ∈ R_n, k ≠ j ∧ 0 < a(k, j)}`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5. -/
def reachSet (a : Fin d → Fin d → ℝ) (ι : Fin d) : ℕ → Set (Fin d)
  | 0 => {ι}
  | n + 1 => reachSet a ι n ∪ {j | ∃ k ∈ reachSet a ι n, k ≠ j ∧ 0 < a k j}

/-- **Number of percolation steps.** `Δ_ι`, the least `n` with `R_n` equal to all colonies
(`sInf ∅ = 0` in `ℕ`).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
noncomputable def percolationSteps (a : Fin d → Fin d → ℝ) (ι : Fin d) : ℕ :=
  sInf {n | reachSet a ι n = Set.univ}

/-- **The deterministic epidemic `𝓘^{ι,γ}`.** Colony `j` is in state `1` at time `t` if it
lies in `R_n` for some `n` with `(1 - γ) n ≤ t`, and in state `0` otherwise.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
noncomputable def deterministicEpidemic (a : Fin d → Fin d → ℝ) (ι : Fin d) (γ t : ℝ)
    (j : Fin d) : ℕ :=
  {j | ∃ n : ℕ, j ∈ reachSet a ι n ∧ (1 - γ) * n ≤ t}.indicator 1 j

/-- **Fixation time of the deterministic epidemic.**
`S_{𝓘^{ι,γ}} = inf {t ≥ 0 | 𝓘^{ι,γ}(t) = 1}` (`sInf ∅ = 0` in `ℝ`).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
noncomputable def deterministicEpidemicTime (a : Fin d → Fin d → ℝ) (ι : Fin d) (γ : ℝ) : ℝ :=
  sInf {t | 0 ≤ t ∧ ∀ j, deterministicEpidemic a ι γ t j = 1}

/-- **Reach sets grow.** `R_m ⊆ R_n` for `m ≤ n`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
theorem reachSet_mono (a : Fin d → Fin d → ℝ) (ι : Fin d) : Monotone (reachSet a ι) :=
  monotone_nat_of_le_succ fun _ => Set.subset_union_left

/-- **Percolation reaches every colony.** If every colony `j` is reached from `ι` along a chain
of distinct colonies `k → l` with `a(k, l) > 0`, then `R_n` is the set of all colonies for some
`n`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
theorem exists_reachSet_eq_univ {a : Fin d → Fin d → ℝ} {ι : Fin d}
    (ha : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a k l) ι j) :
    ∃ n, reachSet a ι n = Set.univ := by
  have hj : ∀ j, ∃ n, j ∈ reachSet a ι n := by
    intro j
    have h := ha j
    induction h with
    | refl => exact ⟨0, rfl⟩
    | tail _ hkl ih =>
      obtain ⟨n, hn⟩ := ih
      exact ⟨n + 1, Or.inr ⟨_, hn, hkl.1, hkl.2⟩⟩
  choose n hn using hj
  exact ⟨Finset.univ.sup n, Set.eq_univ_of_forall fun j =>
    reachSet_mono a ι (Finset.le_sup (Finset.mem_univ j)) (hn j)⟩

/-- **Fixation time of the deterministic epidemic is `(1 - γ) Δ_ι`.** If every colony is reached
from `ι` along a chain of distinct colonies `k → l` with `a(k, l) > 0` and `γ ≤ 1`, then
`S_{𝓘^{ι,γ}} = (1 - γ) Δ_ι`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.1. -/
theorem deterministicEpidemicTime_eq {a : Fin d → Fin d → ℝ} {ι : Fin d}
    (ha : ∀ j, Relation.ReflTransGen (fun k l => k ≠ l ∧ 0 < a k l) ι j) {γ : ℝ}
    (hγ : γ ≤ 1) :
    deterministicEpidemicTime a ι γ = (1 - γ) * percolationSteps a ι := by
  set Δ := percolationSteps a ι with hΔ
  have hmem : reachSet a ι Δ = Set.univ :=
    Nat.sInf_mem (s := {n | reachSet a ι n = Set.univ}) (exists_reachSet_eq_univ ha)
  have hle : ∀ m, reachSet a ι m = Set.univ → Δ ≤ m := fun m hm => Nat.sInf_le hm
  have hind : ∀ t j, deterministicEpidemic a ι γ t j = 1 ↔
      ∃ n : ℕ, j ∈ reachSet a ι n ∧ (1 - γ) * n ≤ t := by
    intro t j
    unfold deterministicEpidemic
    by_cases h : ∃ n : ℕ, j ∈ reachSet a ι n ∧ (1 - γ) * n ≤ t
    · simp only [Set.indicator_of_mem (show j ∈ {j | ∃ n : ℕ, j ∈ reachSet a ι n ∧
        (1 - γ) * n ≤ t} from h), Pi.one_apply, h]
    · simp only [Set.indicator_of_notMem (show j ∉ {j | ∃ n : ℕ, j ∈ reachSet a ι n ∧
        (1 - γ) * n ≤ t} from h), h, iff_false]
      exact zero_ne_one
  apply IsLeast.csInf_eq
  refine ⟨⟨mul_nonneg (by linarith) (Nat.cast_nonneg _), fun j =>
    (hind _ j).2 ⟨Δ, hmem ▸ Set.mem_univ j, le_rfl⟩⟩, ?_⟩
  rintro t ⟨ht0, ht⟩
  rcases eq_or_lt_of_le hγ with h1 | h1
  · simp [h1, ht0]
  by_contra hlt
  have hlt' := not_le.mp hlt
  have hpos : 0 < 1 - γ := by linarith
  have key : ∀ j, ∃ n, j ∈ reachSet a ι n ∧ n < Δ := by
    intro j
    obtain ⟨n, hn, hnt⟩ := (hind t j).1 (ht j)
    refine ⟨n, hn, ?_⟩
    have : (n : ℝ) < Δ := by
      by_contra h
      have h' := mul_le_mul_of_nonneg_left (not_lt.mp h) hpos.le
      linarith
    exact_mod_cast this
  obtain ⟨n0, -, hn0⟩ := key ι
  have hall : ∀ j, j ∈ reachSet a ι (Δ - 1) := fun j => by
    obtain ⟨n, hn, hnΔ⟩ := key j
    exact reachSet_mono a ι (by omega) hn
  have := hle _ (Set.eq_univ_of_forall hall)
  omega

/-- **Cumulative infection hazard.** For infection times `τ` and colony `j`,
`Λ_j(τ)(t) = ∑_{k ≠ j} ofReal(2 ρ_k a(k, j)) · (t - (τ_k + 1))` in `[0, ∞]`; subtraction is
truncated at `0`, `ofReal` sends negative numbers to `0`, and `t - ⊤ = 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
noncomputable def cumulativeHazard (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (τ : Fin d → ℝ≥0∞) (j : Fin d) (t : ℝ≥0∞) : ℝ≥0∞ :=
  ∑ k ∈ Finset.univ.erase j, ENNReal.ofReal (2 * ρ k * a k j) * (t - (τ k + 1))

/-- **Infection-time update.** Given exponential clocks `E` and candidate infection times `τ`,
the founder colony `ι` gets time `0` and colony `j ≠ ι` gets
`inf {t | E_j ≤ Λ_j(τ)(t)}` (`sInf ∅ = ⊤`).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
noncomputable def infectionUpdate (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) (τ : Fin d → ℝ≥0∞) (j : Fin d) : ℝ≥0∞ :=
  if j = ι then 0 else sInf {t | E j ≤ cumulativeHazard a ρ τ j t}

/-- **Infection times of the random epidemic `𝓙^ι`.** The infimum over `n` of the `n`-th
iterate of `infectionUpdate a ρ ι E` started from the constant `⊤`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
noncomputable def epidemicTimes (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) (j : Fin d) : ℝ≥0∞ :=
  ⨅ n : ℕ, (infectionUpdate a ρ ι E)^[n] (fun _ => ⊤) j

/-- **State of the random epidemic.** For infection times `τ`, colony `j` is in state `2`
(infectious) at time `t` if `τ_j + 1 ≤ t`, in state `1` (infected, not yet infectious) if
`τ_j ≤ t < τ_j + 1`, and in state `0` otherwise.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
noncomputable def epidemicState (τ : Fin d → ℝ≥0∞) (t : ℝ≥0∞) (j : Fin d) : ℕ :=
  if τ j + 1 ≤ t then 2 else if τ j ≤ t then 1 else 0

/-- **Fixation time of the random epidemic.**
`S_{𝓙^ι} = inf {t | 𝓙^ι(t) = 2}` for the infection times `epidemicTimes a ρ ι E`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
noncomputable def randomEpidemicTime (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) : ℝ≥0∞ :=
  sInf {t | ∀ j, epidemicState (epidemicTimes a ρ ι E) t j = 2}

private theorem infectionUpdate_mono (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) : Monotone (infectionUpdate a ρ ι E) := by
  intro τ τ' h j
  unfold infectionUpdate
  split_ifs
  · exact le_rfl
  refine sInf_le_sInf fun t (ht : E j ≤ _) => show E j ≤ _ from le_trans ht ?_
  exact Finset.sum_le_sum fun k _ =>
    mul_le_mul_right (tsub_le_tsub_left (add_le_add (h k) le_rfl) t) _

private theorem min_sInf_eq (S : Set ℝ≥0∞) (c : ℝ≥0∞) :
    min (sInf S) c = min (sInf (S ∩ Iic c)) c := by
  apply le_antisymm
  · exact min_le_min_right c (sInf_le_sInf inter_subset_left)
  · refine le_min (le_sInf fun s hs => ?_) (min_le_right _ _)
    rcases le_total s c with h | h
    · exact (min_le_left _ _).trans (sInf_le ⟨hs, h⟩)
    · exact (min_le_right _ _).trans h

private theorem tsub_eq_of_min_eq {x y T t : ℝ≥0∞} (h : min x T = min y T) (ht : t ≤ T + 1) :
    t - (x + 1) = t - (y + 1) := by
  rcases lt_or_ge x T with hx | hx
  · rcases lt_or_ge y T with hy | hy
    · rw [min_eq_left hx.le, min_eq_left hy.le] at h
      rw [h]
    · rw [min_eq_left hx.le, min_eq_right hy] at h
      exact absurd h hx.ne
  · rcases lt_or_ge y T with hy | hy
    · rw [min_eq_right hx, min_eq_left hy.le] at h
      exact absurd h.symm hy.ne
    · rw [tsub_eq_zero_of_le (ht.trans (add_le_add hx le_rfl)),
        tsub_eq_zero_of_le (ht.trans (add_le_add hy le_rfl))]

private theorem infectionUpdate_window {a : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {ι : Fin d}
    {E : Fin d → ℝ≥0∞} {τ τ' : Fin d → ℝ≥0∞} {T : ℝ≥0∞}
    (h : ∀ k, min (τ k) T = min (τ' k) T) (j : Fin d) :
    min (infectionUpdate a ρ ι E τ j) (T + 1) = min (infectionUpdate a ρ ι E τ' j) (T + 1) := by
  unfold infectionUpdate
  split_ifs with hj
  · rfl
  rw [min_sInf_eq, min_sInf_eq {t | E j ≤ cumulativeHazard a ρ τ' j t}]
  congr 2
  ext t
  simp only [mem_inter_iff, Set.mem_ofPred_eq, mem_Iic]
  have hΛ : t ≤ T + 1 → cumulativeHazard a ρ τ j t = cumulativeHazard a ρ τ' j t := fun ht =>
    Finset.sum_congr rfl fun k _ => by rw [tsub_eq_of_min_eq (h k) ht]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(hΛ h2) ▸ h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(hΛ h2).symm ▸ h1, h2⟩

private theorem eq_of_forall_min_eq {x y : ℝ≥0∞} (h : ∀ n : ℕ, min x (n + 1) = min y (n + 1)) :
    x = y := by
  have aux : ∀ {x y : ℝ≥0∞}, (∀ n : ℕ, min x (n + 1) = min y (n + 1)) → ¬ x < y := by
    intro x y h hxy
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt (ne_top_of_lt hxy)
    have h1 : min x (n + 1) = x := min_eq_left (hn.le.trans le_self_add)
    have h2 : x < min y (n + 1) := lt_min hxy (hn.trans_le le_self_add)
    rw [← h n, h1] at h2
    exact lt_irrefl _ h2
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · exact absurd hxy (aux h)
  · exact hxy
  · exact absurd hxy (aux fun n => (h n).symm)

private theorem iterate_window (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) (n : ℕ) (k : Fin d) :
    min ((infectionUpdate a ρ ι E)^[n] (fun _ => ⊤) k) n =
      min ((infectionUpdate a ρ ι E)^[n + 1] (fun _ => ⊤) k) n := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply' _ (n + 1)]
    push_cast
    exact infectionUpdate_window ih k

private theorem iterate_stable (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) (k : Fin d) {n m : ℕ} (hnm : n ≤ m) :
    min ((infectionUpdate a ρ ι E)^[m] (fun _ => ⊤) k) n =
      min ((infectionUpdate a ρ ι E)^[n] (fun _ => ⊤) k) n := by
  induction m, hnm using Nat.le_induction with
  | base => rfl
  | succ m hnm ih =>
    have hc : (n : ℝ≥0∞) ≤ m := Nat.cast_le.2 hnm
    rw [← ih, ← min_eq_right hc, ← min_assoc, ← min_assoc, ← iterate_window a ρ ι E m k]

private theorem iterate_antitone (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) : Antitone fun n => (infectionUpdate a ρ ι E)^[n] (fun _ => ⊤) := by
  refine antitone_nat_of_succ_le fun n => ?_
  induction n with
  | zero => exact fun _ => le_top
  | succ n ih =>
    change (infectionUpdate a ρ ι E)^[n + 1 + 1] (fun _ => ⊤) ≤
      (infectionUpdate a ρ ι E)^[n + 1] (fun _ => ⊤)
    have e1 := Function.iterate_succ_apply' (infectionUpdate a ρ ι E) (n + 1) (fun _ => ⊤)
    have e2 := Function.iterate_succ_apply' (infectionUpdate a ρ ι E) n (fun _ => ⊤)
    calc (infectionUpdate a ρ ι E)^[n + 1 + 1] (fun _ => ⊤)
        = infectionUpdate a ρ ι E ((infectionUpdate a ρ ι E)^[n + 1] (fun _ => ⊤)) := e1
      _ ≤ infectionUpdate a ρ ι E ((infectionUpdate a ρ ι E)^[n] (fun _ => ⊤)) :=
          infectionUpdate_mono a ρ ι E ih
      _ = (infectionUpdate a ρ ι E)^[n + 1] (fun _ => ⊤) := e2.symm

private theorem min_epidemicTimes (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) (N : ℕ) (k : Fin d) :
    min (epidemicTimes a ρ ι E k) N = min ((infectionUpdate a ρ ι E)^[N] (fun _ => ⊤) k) N := by
  unfold epidemicTimes
  apply le_antisymm
  · exact min_le_min_right _ (iInf_le (fun n => (infectionUpdate a ρ ι E)^[n] (fun _ => ⊤) k) N)
  · refine le_min (le_iInf fun n => ?_) (min_le_right _ _)
    rcases le_total N n with h | h
    · rw [← iterate_stable a ρ ι E k h]
      exact min_le_left _ _
    · exact (min_le_left _ _).trans (iterate_antitone a ρ ι E h k)

/-- **The infection times solve the epidemic equations.** For every family of clocks `E`, the
times `epidemicTimes a ρ ι E` are a fixed point of `infectionUpdate a ρ ι E`: the founder colony
has time `0` and every other colony is infected when its cumulative hazard reaches its clock.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
theorem infectionUpdate_epidemicTimes (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) :
    infectionUpdate a ρ ι E (epidemicTimes a ρ ι E) = epidemicTimes a ρ ι E := by
  funext j
  refine eq_of_forall_min_eq fun N => ?_
  rw [infectionUpdate_window (τ' := (infectionUpdate a ρ ι E)^[N] (fun _ => ⊤))
    (fun k => min_epidemicTimes a ρ ι E N k) j,
    ← Function.iterate_succ_apply' (infectionUpdate a ρ ι E) N (fun _ => ⊤)]
  have := min_epidemicTimes a ρ ι E (N + 1) j
  push_cast at this
  exact this.symm

/-- **The epidemic equations have one solution.** For every family of clocks `E`, any fixed
point `τ` of `infectionUpdate a ρ ι E` equals `epidemicTimes a ρ ι E`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
theorem eq_epidemicTimes {a : Fin d → Fin d → ℝ} {ρ : Fin d → ℝ} {ι : Fin d}
    {E : Fin d → ℝ≥0∞} {τ : Fin d → ℝ≥0∞} (hτ : infectionUpdate a ρ ι E τ = τ) :
    τ = epidemicTimes a ρ ι E := by
  have hfix := infectionUpdate_epidemicTimes a ρ ι E
  have key : ∀ n : ℕ, ∀ k, min (τ k) n = min (epidemicTimes a ρ ι E k) n := by
    intro n
    induction n with
    | zero => intro k; simp
    | succ n ih =>
      intro k
      have h := infectionUpdate_window (a := a) (ρ := ρ) (ι := ι) (E := E) ih k
      rw [hτ, hfix] at h
      push_cast
      exact h
  funext k
  exact eq_of_forall_min_eq fun n => by exact_mod_cast key (n + 1) k

/-- **The epidemic is fixed one time unit after the last infection.** With at least one colony
(`ι`), `S_{𝓙^ι} = max_j τ_j + 1` for the infection times `τ = epidemicTimes a ρ ι E`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.5.2. -/
theorem randomEpidemicTime_eq (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (E : Fin d → ℝ≥0∞) :
    randomEpidemicTime a ρ ι E = Finset.univ.sup (epidemicTimes a ρ ι E) + 1 := by
  unfold randomEpidemicTime
  set τ := epidemicTimes a ρ ι E
  have hstate : ∀ t j, epidemicState τ t j = 2 ↔ τ j + 1 ≤ t := by
    intro t j
    unfold epidemicState
    split_ifs with h1 h2 <;> simp [h1]
  simp only [hstate]
  apply le_antisymm
  · exact sInf_le fun j => add_le_add (Finset.le_sup (Finset.mem_univ j)) le_rfl
  · refine le_sInf fun t ht => ?_
    obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨ι, Finset.mem_univ ι⟩ τ
    rw [hj]
    exact ht j

/-! ### Solutions, entrance laws and graph processes -/

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Solution of the martingale problem of an interacting Wright–Fisher diffusion.** For a
drift field `m`, colony weights `ρ`, a filtration `ℱ` and a measure `P`, the process `X` takes
values in `[0, 1]^d`, has continuous paths, is adapted to `ℱ`, and for every `C²` function `f`
the process `f (X t) - f (X 0) - ∫₀ᵗ (L f) (X s) ds` is an `ℱ`-martingale, where `L` is
`wfGenerator m ρ`. The drift fields used for (2.1) and (2.5) are `drift α μ b` and
`conditionedDrift α μ b ρ`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
eqs. (2.1) and (2.5); S. N. Ethier and T. G. Kurtz, *Markov Processes*, Wiley (1986), ch. 4. -/
def IsDiffusionSolution (m : (Fin d → ℝ) → Fin d → ℝ) (ρ : Fin d → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  (∀ t ω, X t ω ∈ Set.Icc (0 : Fin d → ℝ) 1) ∧ (∀ ω, Continuous fun t => X t ω) ∧
    StronglyAdapted ℱ X ∧
    ∀ f : (Fin d → ℝ) → ℝ, ContDiff ℝ 2 f →
      Martingale (fun t ω => f (X t ω) - f (X 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), wfGenerator m ρ f (X (Real.toNNReal s) ω)) ℱ P

/-- **Fixation time.** `T_fix = inf {t > 0 | X(t) = 1}` for the path of `X` at `ω`
(`sInf ∅ = 0` in `ℝ≥0`), equation (2.3).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (2.3). -/
noncomputable def fixationTime (X : ℝ≥0 → Ω → Fin d → ℝ) (ω : Ω) : ℝ≥0 :=
  sInf {t | 0 < t ∧ X t ω = 1}

/-- **Entrance law from `0`.** `X` solves the martingale problem with drift field `m` and
weights `ρ`, starts at `0` almost surely, and almost surely `X(t) ≠ 0` for every `t > 0`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Definition 2.2. -/
def IsEntranceLaw (m : (Fin d → ℝ) → Fin d → ℝ) (ρ : Fin d → ℝ) (ℱ : Filtration ℝ≥0 mΩ)
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsDiffusionSolution m ρ ℱ P X ∧ (∀ᵐ ω ∂P, X 0 ω = 0) ∧ ∀ᵐ ω ∂P, ∀ t, 0 < t → X t ω ≠ 0

/-- **Approximation from a founder in colony `ι`.** There are probability measures `P' ε` and
solutions `Y ε` of (2.5) started at `ε e_ι` for `0 < ε ≤ 1`, on one measurable space, whose
finite-dimensional distributions converge to those of `X` under `P` as `ε → 0⁺`: for all times
`t_1, …, t_n` and every bounded continuous `g`,
`E[g(Y ε (t_1), …, Y ε (t_n))] → E[g(X(t_1), …, X(t_n))]`.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 b) and Remark 2.3. -/
def IsFounderLimit (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  ∃ (Ω' : Type) (m' : MeasurableSpace Ω') (P' : ℝ → Measure Ω')
    (ℱ' : ℝ → Filtration ℝ≥0 m') (Y : ℝ → ℝ≥0 → Ω' → Fin d → ℝ),
    (∀ ε, 0 < ε → ε ≤ 1 → IsProbabilityMeasure (P' ε) ∧
      IsDiffusionSolution (conditionedDrift α μ b ρ) ρ (ℱ' ε) (P' ε) (Y ε) ∧
      ∀ᵐ ω ∂(P' ε), Y ε 0 ω = Pi.single ι ε) ∧
    ∀ (n : ℕ) (τ : Fin n → ℝ≥0) (g : BoundedContinuousFunction (Fin n → Fin d → ℝ) ℝ),
      Tendsto (fun ε => ∫ ω, g (fun k => Y ε (τ k) ω) ∂(P' ε)) (𝓝[>] 0)
        (𝓝 (∫ ω, g (fun k => X (τ k) ω) ∂P))

/-- **Solution with founder in colony `ι`.** `X` is an entrance law from `0` for (2.5) with
filtration `ℱ` and measure `P`, and `IsFounderLimit α μ b ρ ι P X` holds.

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Theorem 1 b) and Remark 2.3. -/
def IsFounderSolution (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ) (ι : Fin d)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (X : ℝ≥0 → Ω → Fin d → ℝ) : Prop :=
  IsEntranceLaw (conditionedDrift α μ b ρ) ρ ℱ P X ∧ IsFounderLimit α μ b ρ ι P X

/-- **Counting process of the ancestral selection graph.** `K` is adapted to `ℱ`, each path is
constant on some interval `[t, t + ε)` after every time `t`, and for every finitely supported
`F : ℕ^d → ℝ` the process `F(K t) - F(K 0) - ∫₀ᵗ (Q F)(K s) ds` is an `ℱ`-martingale, where `Q`
is `asgGenerator α μ b ρ` (rates (3.7)).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Section 3.2, eq. (3.7). -/
def IsASGCountingProcess (α μ : ℝ) (b : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (K : ℝ≥0 → Ω → Fin d → ℕ) : Prop :=
  (∀ t, Measurable[ℱ t] (K t)) ∧
    (∀ ω t, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, t ≤ s → s < t + ε → K s ω = K t ω) ∧
    ∀ F : (Fin d → ℕ) → ℝ, (Function.support F).Finite →
      Martingale (fun t ω => F (K t ω) - F (K 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), asgGenerator α μ b ρ F (K (Real.toNNReal s) ω)) ℱ P

/-- **The marked ancestral selection graph `(L, M)`.** `Z` is adapted to `ℱ`, each path is
constant on some interval `[t, t + ε)` after every time `t`, and for every finitely supported
`F` the process `F(Z t) - F(Z 0) - ∫₀ᵗ (G F)(Z s) ds` is an `ℱ`-martingale, where `G` is
`markedGenerator α μ a ρ` (the rates of Proposition 3.1).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769,
Proposition 3.1. -/
def IsMarkedASGProcess (α μ : ℝ) (a : Fin d → Fin d → ℝ) (ρ : Fin d → ℝ)
    (ℱ : Filtration ℝ≥0 mΩ) (P : Measure Ω) (Z : ℝ≥0 → Ω → (Fin d → ℕ) × (Fin d → ℕ)) :
    Prop :=
  (∀ t, Measurable[ℱ t] (Z t)) ∧
    (∀ ω t, ∃ ε : ℝ≥0, 0 < ε ∧ ∀ s, t ≤ s → s < t + ε → Z s ω = Z t ω) ∧
    ∀ F : (Fin d → ℕ) × (Fin d → ℕ) → ℝ, (Function.support F).Finite →
      Martingale (fun t ω => F (Z t ω) - F (Z 0 ω) -
        ∫ s in (0 : ℝ)..(t : ℝ), markedGenerator α μ a ρ F (Z (Real.toNNReal s) ω)) ℱ P

/-- **Time at which every particle is marked.** `T = inf {t ≥ 0 | M_t = L_t}` for the path
`Z = (L, M)` at `ω` (`sInf ∅ = 0` in `ℝ≥0`), equation (3.3).

Source: Greven, Pfaffelhuber, Pokalyuk, Wakolbinger, *The fixation time of a strongly beneficial
allele in a structured population*, Electron. J. Probab. 21 (2016), arXiv:1402.1769, eq. (3.3). -/
noncomputable def markedHitTime (Z : ℝ≥0 → Ω → (Fin d → ℕ) × (Fin d → ℕ)) (ω : Ω) : ℝ≥0 :=
  sInf {t | (Z t ω).2 = (Z t ω).1}

end Domains.Biology.PopulationGenetics.StructuredSweep

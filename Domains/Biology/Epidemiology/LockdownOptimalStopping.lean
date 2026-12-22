/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BlumenthalZeroOne
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.HittingTime
public import Mathlib.Probability.Process.Stopping

/-!
# Lockdown entry and exit as nested optimal stopping on a stochastic SIR chain

Huberts and Thijssen (2023) model the timing of a lockdown on a stochastic SIR epidemic in a
population of `N` individuals. The state `X t = (I t, R t)` (infected, removed) is a
continuous-time Markov chain on `E = {(i, r) ∈ ℕ² | i + r ≤ N}`. In policy mode `m ∈ {0, 1}`
(no lockdown, lockdown) an infection `(i, r) → (i + 1, r)` occurs at rate
`λ_m(i, r) = β_m i S(i, r) / N`, where `S(i, r) = N - i - r`, and a recovery
`(i, r) → (i - 1, r + 1)` at rate `μ_m(i, r) = γ_m i`. Running costs are
`c_m(i, r) = δ_E(i, r) i + δ_L 1{m = 1}`, entering the lockdown costs `K_{01}` and exiting it
`K_{10}`, and costs are discounted at rate `ρ`.

This file sets up the model and the three value functions of the source:

* `G(x) = E⁰_x ∫_0^∞ e^{-ρt} c_0(X_t) dt`, the expected discounted cost after the lockdown
  (`Params.postValue`, the source's (4));
* `F(x) = inf_τ E¹_x [e^{-ρτ} (G(X_τ) + K_{10}) + ∫_0^τ e^{-ρt} c_1(X_t) dt]`, the value in
  lockdown (`Params.exitValue`, the source's (7));
* `V(x) = inf_τ E⁰_x [e^{-ρτ} (F(X_τ) + K_{01}) + ∫_0^τ e^{-ρt} c_0(X_t) dt]`, the value before
  the lockdown (`Params.entryValue`, the source's (9));

where `E^m_x` is the expectation for the chain with generator `Q^m` started at `x`, and `τ` runs
over the stopping times of the natural filtration of the chain. The chain is the path process
`ProbabilityTheory.ctmcPath` of the generator under the law `ProbabilityTheory.ctmcInputMeasure`
of its driving steps.

## Main definitions

* `State N`: the state space `E`.
* `infectionRate`, `recoveryRate`, `jumpRate`, `generator`: the rates and the generator `Q`.
* `Params N`: the data `β_m, γ_m, δ_E, δ_L, K_{01}, K_{10}, ρ` of the problem with their hypotheses.
* `pathFiltration Q x`: the natural filtration of the chain with generator `Q` started at `x`.
* `stoppedCost`, `stoppingValue`: the expected discounted cost of stopping at a random time and
  its infimum over stopping times.
* `continuationCost`: the right-hand side
  `c(x) / (ρ - q_{xx}) + ∑_{y ≠ x} q_{xy} / (ρ - q_{xx}) φ(y)` of the source's recursions (5),
  (8) and (10).
* `Params.postValue`, `Params.exitValue`, `Params.entryValue`: `G`, `F` and `V`.

## Main results

* `isRateMatrix_generator`: for `β, γ ≥ 0` the generator is a rate matrix.
* `generator_self`: the diagonal entry is `-(λ(x) + μ(x))`.
* `generator_of_infected_eq_zero`: the rows of the absorbing states `i = 0` vanish.
* `continuationCost_of_row_eq_zero`: at such a state the continuation cost is `c(x) / ρ`.

## References

* N. F. D. Huberts and J. J. J. Thijssen, *Optimal timing of non-pharmaceutical interventions
  during an epidemic*, European Journal of Operational Research 305(3) (2023) 1366–1389,
  <https://doi.org/10.1016/j.ejor.2022.06.034>, Section 2 and Section 3.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace Domains.Biology.Epidemiology.LockdownOptimalStopping

/-- The state space `E = {(i, r) ∈ ℕ² | i + r ≤ N}` of the stochastic SIR chain in a population of
`N` individuals: `i` infected and `r` removed members. The coordinates are stored in
`Fin (N + 1)`, which loses nothing since `i, r ≤ N`. -/
abbrev State (N : ℕ) : Type := {x : Fin (N + 1) × Fin (N + 1) // (x.1 : ℕ) + x.2 ≤ N}

namespace State

variable {N : ℕ}

/-- The number `i` of infected members. -/
def infected (x : State N) : ℕ := x.1.1

/-- The number `r` of removed members. -/
def removed (x : State N) : ℕ := x.1.2

/-- The number `S(i, r) = N - i - r` of susceptible members. -/
def susceptible (x : State N) : ℕ := N - x.infected - x.removed

/-- A state has at most `N` infected and removed members together. -/
theorem infected_add_removed_le (x : State N) : x.infected + x.removed ≤ N := x.2

/-- Two states are equal when their numbers of infected and of removed members agree. -/
theorem eq_iff {x y : State N} : x = y ↔ x.infected = y.infected ∧ x.removed = y.removed := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl⟩
  · rintro ⟨h₁, h₂⟩
    exact Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₂))

/-- The state `(i, r)` for `i + r ≤ N`. -/
def mk (i r : ℕ) (h : i + r ≤ N) : State N := ⟨(⟨i, by omega⟩, ⟨r, by omega⟩), h⟩

@[simp] theorem infected_mk (i r : ℕ) (h : i + r ≤ N) : (mk i r h).infected = i := rfl

@[simp] theorem removed_mk (i r : ℕ) (h : i + r ≤ N) : (mk i r h).removed = r := rfl

end State

open State

variable {N : ℕ}

/-- The infection rate `λ(x) = β i S(x) / N` at `x = (i, r)`, with `x / 0 = 0` for `N = 0`. -/
noncomputable def infectionRate (N : ℕ) (β : ℝ) (x : State N) : ℝ :=
  β * x.infected * x.susceptible / N

/-- The recovery rate `μ(x) = γ i` at `x = (i, r)`. -/
noncomputable def recoveryRate (γ : ℝ) (x : State N) : ℝ := γ * x.infected

/-- The jump rate `q_{xy}` from `x` to `y`: `λ(x)` if `y - x = (1, 0)` (an infection), `μ(x)` if
`y - x = (-1, 1)` (a recovery), and `0` otherwise. -/
noncomputable def jumpRate (N : ℕ) (β γ : ℝ) (x y : State N) : ℝ :=
  if y.infected = x.infected + 1 ∧ y.removed = x.removed then infectionRate N β x
  else if y.infected + 1 = x.infected ∧ y.removed = x.removed + 1 then recoveryRate γ x
  else 0

/-- The generator `Q = (q_{xy})` of the stochastic SIR chain with infection rate `β` and recovery
rate `γ` (Huberts and Thijssen 2023, (1)): off the diagonal `q_{xy}` is `jumpRate`, and
`q_{xx} = -∑_{y ≠ x} q_{xy}`. -/
noncomputable def generator (N : ℕ) (β γ : ℝ) : Matrix (State N) (State N) ℝ := fun x y =>
  if y = x then -∑ z ∈ univ.erase x, jumpRate N β γ x z else jumpRate N β γ x y

/-- Off the diagonal the generator is the jump rate. -/
theorem generator_of_ne {β γ : ℝ} {x y : State N} (h : y ≠ x) :
    generator N β γ x y = jumpRate N β γ x y := by
  simp [generator, h]

/-- For `β, γ ≥ 0` the jump rates are nonnegative. -/
theorem jumpRate_nonneg {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) (x y : State N) :
    0 ≤ jumpRate N β γ x y := by
  unfold jumpRate infectionRate recoveryRate
  split_ifs <;> positivity

/-- For `β, γ ≥ 0` the generator of the stochastic SIR chain is a rate matrix. -/
theorem isRateMatrix_generator {β γ : ℝ} (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    IsRateMatrix (generator N β γ) where
  nonneg_of_ne x y hxy := by
    rw [generator_of_ne (Ne.symm hxy)]
    exact jumpRate_nonneg hβ hγ x y
  sum_row x := by
    rw [← add_sum_erase _ _ (mem_univ x),
      sum_congr rfl fun y hy => generator_of_ne (β := β) (γ := γ) (ne_of_mem_erase hy)]
    simp [generator]

/-- At an absorbing state, with no infected member, both rates vanish and so does the whole row
of the generator. -/
theorem generator_of_infected_eq_zero {β γ : ℝ} {x : State N} (hx : x.infected = 0)
    (y : State N) : generator N β γ x y = 0 := by
  have hj : ∀ z, jumpRate N β γ x z = 0 := fun z => by
    simp [jumpRate, infectionRate, hx]
  by_cases h : y = x
  · simp [generator, h, hj]
  · rw [generator_of_ne h, hj]

/-- A sum over `y ≠ x` of `a` on the states satisfying `P` is `a` when `P` holds exactly at one
state `z₀ ≠ x`. -/
private lemma sum_ite_eq_single {x z₀ : State N} (P : State N → Prop) [DecidablePred P] (a : ℝ)
    (hz₀ : z₀ ≠ x) (hP : ∀ z, P z ↔ z = z₀) :
    ∑ z ∈ univ.erase x, (if P z then a else 0) = a := by
  rw [sum_eq_single_of_mem z₀ (mem_erase.2 ⟨hz₀, mem_univ _⟩)]
  · simp [(hP z₀).2 rfl]
  · intro z _ hz
    simp [show ¬ P z from fun h => hz ((hP z).1 h)]

/-- The diagonal entry of the generator is minus the total rate `λ(x) + μ(x)` of leaving `x`: an
infection from `x` is possible exactly when `S(x) > 0`, and a recovery exactly when `i > 0`, and
otherwise the corresponding rate is `0`. -/
theorem generator_self (β γ : ℝ) (x : State N) :
    generator N β γ x x = -(infectionRate N β x + recoveryRate γ x) := by
  classical
  have h0 : generator N β γ x x = -∑ z ∈ univ.erase x, jumpRate N β γ x z := by
    simp [generator]
  have hsplit : ∀ z ∈ univ.erase x, jumpRate N β γ x z =
      (if z.infected = x.infected + 1 ∧ z.removed = x.removed then infectionRate N β x else 0) +
      (if z.infected + 1 = x.infected ∧ z.removed = x.removed + 1 then recoveryRate γ x
        else 0) := by
    intro z _
    unfold jumpRate
    by_cases h₁ : z.infected = x.infected + 1 ∧ z.removed = x.removed <;> simp [h₁]
  have hx := x.infected_add_removed_le
  rw [h0, sum_congr rfl hsplit, sum_add_distrib]
  congr 2
  · by_cases hS : x.infected + 1 + x.removed ≤ N
    · refine sum_ite_eq_single _ _ (z₀ := State.mk (x.infected + 1) x.removed hS) ?_ fun z => ?_
      · intro h
        have := congrArg State.infected h
        simp at this
      · rw [State.eq_iff]
        simp
    · have hS0 : x.susceptible = 0 := by unfold susceptible; omega
      have hz : ∀ z : State N, ¬ (z.infected = x.infected + 1 ∧ z.removed = x.removed) := by
        intro z hz'
        have := z.infected_add_removed_le
        omega
      simp [hz, infectionRate, hS0]
  · by_cases hI : 0 < x.infected
    · refine sum_ite_eq_single _ _
        (z₀ := State.mk (x.infected - 1) (x.removed + 1) (by omega)) ?_ fun z => ?_
      · intro h
        have := congrArg State.removed h
        simp at this
      · rw [State.eq_iff]
        simp only [infected_mk, removed_mk]
        omega
    · have hI0 : x.infected = 0 := by omega
      simp [recoveryRate, hI0]

/-! ### The lockdown problem -/

/-- The data of the lockdown problem of Huberts and Thijssen (2023, Section 2): in policy mode
`m ∈ {0, 1}` (`0` no lockdown, `1` lockdown) the infection rate `β m > 0` and the recovery rate
`γ m > 0`; the per-patient cost `δ_E : E → [0, ∞)` with `δ_E(0, r) = 0`; the lockdown cost flow
`δ_L > 0`; the sunk costs `K_{01} ≥ 0` of entering and `K_{10} ≥ 0` of exiting the lockdown; and
the discount rate `ρ > 0`. -/
structure Params (N : ℕ) where
  /-- The infection rate `β_m` in mode `m`. -/
  β : Fin 2 → ℝ
  /-- The recovery rate `γ_m` in mode `m`. -/
  γ : Fin 2 → ℝ
  β_pos : ∀ m, 0 < β m
  γ_pos : ∀ m, 0 < γ m
  /-- The per-patient epidemic cost `δ_E`. -/
  δE : State N → ℝ
  δE_nonneg : ∀ x, 0 ≤ δE x
  δE_of_infected_eq_zero : ∀ x : State N, x.infected = 0 → δE x = 0
  /-- The lockdown cost flow `δ_L`. -/
  δL : ℝ
  δL_pos : 0 < δL
  /-- The sunk cost `K_{01}` of entering the lockdown (switching from mode `0` to mode `1`). -/
  K01 : ℝ
  /-- The sunk cost `K_{10}` of exiting the lockdown (switching from mode `1` to mode `0`). -/
  K10 : ℝ
  K01_nonneg : 0 ≤ K01
  K10_nonneg : 0 ≤ K10
  /-- The discount rate `ρ`. -/
  ρ : ℝ
  ρ_pos : 0 < ρ

/-- The natural filtration `σ(X_s : s ≤ t)` of the chain `X = ctmcPath Q x` with generator `Q`
started at `x`, on the space of driving steps. -/
noncomputable def pathFiltration (Q : Matrix (State N) (State N) ℝ) (x : State N) :
    Filtration ℝ≥0 (inferInstance : MeasurableSpace (ℕ → (State N → State N) × ℝ)) :=
  MathlibExt.Probability.BlumenthalZeroOne.naturalFiltration (fun t ω => ctmcPath Q x ω t)
    (fun t => measurable_ctmcPath x t)

/-- The expected discounted cost `E_x [e^{-ρτ} g(X_τ) + ∫_0^τ e^{-ρt} c(X_t) dt]` of the chain `X`
with generator `Q` started at `x`, stopped at the random time `τ` with terminal cost `g` and
running cost `c`. The terminal term is `0` where `τ = ∞`. -/
noncomputable def stoppedCost {Q : Matrix (State N) (State N) ℝ} (hQ : IsRateMatrix Q) (ρ : ℝ)
    (c g : State N → ℝ) (τ : (ℕ → (State N → State N) × ℝ) → ℝ≥0∞) (x : State N) : ℝ :=
  ∫ ω, ((if τ ω = ∞ then 0 else Real.exp (-(ρ * (τ ω).toReal)) * g (ctmcPath Q x ω (τ ω).toNNReal))
      + ∫ t in Set.Ioi (0 : ℝ), if ENNReal.ofReal t < τ ω then
          Real.exp (-(ρ * t)) * c (ctmcPath Q x ω t.toNNReal) else 0) ∂ctmcInputMeasure hQ

/-- The value `inf_τ E_x [e^{-ρτ} g(X_τ) + ∫_0^τ e^{-ρt} c(X_t) dt]` of the stopping problem, the
infimum running over the stopping times `τ` of the natural filtration of the chain started at
`x` (`stoppedCost`). -/
noncomputable def stoppingValue {Q : Matrix (State N) (State N) ℝ} (hQ : IsRateMatrix Q) (ρ : ℝ)
    (c g : State N → ℝ) (x : State N) : ℝ :=
  ⨅ τ : {τ : (ℕ → (State N → State N) × ℝ) → ℝ≥0∞ // IsStoppingTime (pathFiltration Q x) τ},
    stoppedCost hQ ρ c g τ.1 x

/-- The cost `c(x) / (ρ - q_{xx}) + ∑_{y ≠ x} q_{xy} / (ρ - q_{xx}) φ(y)` of continuing at `x`: the
expected discounted running cost `c` until the first jump of the chain with generator `Q`, plus
the expected discounted cost `φ` at the state it jumps to. -/
noncomputable def continuationCost (Q : Matrix (State N) (State N) ℝ) (ρ : ℝ) (c φ : State N → ℝ)
    (x : State N) : ℝ :=
  c x / (ρ - Q x x) + ∑ y ∈ univ.erase x, Q x y / (ρ - Q x x) * φ y

/-- At a state whose row of `Q` vanishes, such as an absorbing state of the SIR chain
(`generator_of_infected_eq_zero`), the continuation cost is `c(x) / ρ`. -/
theorem continuationCost_of_row_eq_zero {Q : Matrix (State N) (State N) ℝ} {x : State N}
    (hx : ∀ y, Q x y = 0) (ρ : ℝ) (c φ : State N → ℝ) :
    continuationCost Q ρ c φ x = c x / ρ := by
  simp [continuationCost, hx]

namespace Params

variable (p : Params N)

/-- The generator `Q^m` of the chain in mode `m`. -/
noncomputable def generator (m : Fin 2) : Matrix (State N) (State N) ℝ :=
  LockdownOptimalStopping.generator N (p.β m) (p.γ m)

/-- The generator in each mode is a rate matrix. -/
theorem isRateMatrix (m : Fin 2) : IsRateMatrix (p.generator m) :=
  isRateMatrix_generator (p.β_pos m).le (p.γ_pos m).le

/-- The running cost `c_m(i, r) = δ_E(i, r) i + δ_L 1{m = 1}` in mode `m` (the source's (2)). -/
noncomputable def cost (m : Fin 2) (x : State N) : ℝ :=
  p.δE x * x.infected + if m = 1 then p.δL else 0

/-- The expected discounted cost `G(x) = E⁰_x ∫_0^∞ e^{-ρt} c_0(X_t) dt` after the lockdown, in
mode `0` forever (the source's (4)). -/
noncomputable def postValue (x : State N) : ℝ :=
  stoppedCost (p.isRateMatrix 0) p.ρ (p.cost 0) 0 (fun _ => ∞) x

/-- The value in lockdown,
`F(x) = inf_τ E¹_x [e^{-ρτ} (G(X_τ) + K_{10}) + ∫_0^τ e^{-ρt} c_1(X_t) dt]` (the source's (7)). -/
noncomputable def exitValue (x : State N) : ℝ :=
  stoppingValue (p.isRateMatrix 1) p.ρ (p.cost 1) (fun y => p.postValue y + p.K10) x

/-- The value before the lockdown,
`V(x) = inf_τ E⁰_x [e^{-ρτ} (F(X_τ) + K_{01}) + ∫_0^τ e^{-ρt} c_0(X_t) dt]` (the source's
(9)). -/
noncomputable def entryValue (x : State N) : ℝ :=
  stoppingValue (p.isRateMatrix 0) p.ρ (p.cost 0) (fun y => p.exitValue y + p.K01) x

end Params

end Domains.Biology.Epidemiology.LockdownOptimalStopping

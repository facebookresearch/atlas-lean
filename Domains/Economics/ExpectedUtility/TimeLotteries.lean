/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Economics.ExpectedUtility.VonNeumannMorgenstern
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Time lotteries and stochastic impatience

DeJarnette, Dillenberger, Gottlieb and Ortoleva study preferences over simple lotteries on dated
prizes `(x, t) ∈ [w, b] × T`. A *time lottery* pays a fixed prize at a random date, and a
preference is *risk seeking over time lotteries* (RSTL) if no sure date is better than a time
lottery with the same prize and the same mean date. *Stochastic impatience* asks that, between two
fifty-fifty lotteries, the one pairing the higher prize with the earlier date is weakly preferred.

This file sets up the dated-prize lotteries, the axioms on preferences over them and the two
properties; the statement that the axioms and stochastic impatience force RSTL is
`WantedExt.Economics.TimeLotteriesWanted`.

Lotteries are Mathlib's `Convexity.StdSimplex ℝ X` (finitely supported probability weights, so
simple lotteries) and mixtures are the pointwise `mix` of
`Domains.Economics.ExpectedUtility.VonNeumannMorgenstern`, whose preference relations,
independence axiom and strict preference this file reuses.

## References

[P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and stochastic
impatience* (Section 2, Definition 1, and Section 3, Definition 2 and Axioms 1–5, pp. 4–5 and
9–10 of the accepted version)][dejarnette2020time]
-/

@[expose] public section

open Convexity

namespace MathlibExt.Economics.ExpectedUtility.TimeLotteries

/-! ### Dated prizes and lotteries -/

/-- **Dated prizes.** An outcome `(x, t) ∈ [w, b] × T` pays the amount `x` in `t` periods.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version)][dejarnette2020time]. -/
abbrev Outcome (w b : ℝ) (T : Set ℝ) : Type :=
  Set.Icc w b × T

/-- **Lotteries.** `Δ` is the set of simple lotteries over `[w, b] × T`: finitely supported
probability weights on the dated prizes.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version)][dejarnette2020time]. -/
abbrev Lottery (w b : ℝ) (T : Set ℝ) : Type :=
  StdSimplex ℝ (Outcome w b T)

variable {w b : ℝ} {T : Set ℝ}

/-- **Degenerate lottery.** `δ_(x,t)` gives the prize `x` at date `t` with certainty.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version)][dejarnette2020time]. -/
noncomputable def sure (x : Set.Icc w b) (t : T) : Lottery w b T :=
  StdSimplex.single (x, t)

/-- **Fifty-fifty mixture.** `½ p + ½ q`, the pointwise mixture.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 9 of the accepted version, Definition 2)][dejarnette2020time];
the mixture is `mix` of `Domains.Economics.ExpectedUtility.VonNeumannMorgenstern`. -/
noncomputable def half (p q : Lottery w b T) : Lottery w b T :=
  mix (1 / 2) (by norm_num) (by norm_num) p q

/-- **Topology of weak convergence.** The topology on simple lotteries in which `qᵢ → q` when
`∑ qᵢ(o) f(o) → ∑ q(o) f(o)` for every bounded continuous `f` on the dated prizes: the initial
topology of these expectations.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version, Δ endowed with the topology of
weak convergence)][dejarnette2020time]; writing it as the initial topology of the expectations of
bounded continuous functions is the reading here. -/
@[reducible] def weakTopology (w b : ℝ) (T : Set ℝ) : TopologicalSpace (Lottery w b T) :=
  TopologicalSpace.induced
    (fun q (f : BoundedContinuousFunction (Outcome w b T) ℝ) => q.weights.sum fun o r => r * f o)
    inferInstance

/-! ### Dates -/

/-- **Discrete dates.** `T` consists of consecutive nonnegative integers starting at `0`: it is
`{0, 1, …, N}` for some `N`, or all of `ℕ` (`N = ⊤`).

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version, "discrete
time")][dejarnette2020time]. -/
def IsDiscreteDates (T : Set ℝ) : Prop :=
  ∃ N : ℕ∞, T = {t : ℝ | ∃ n : ℕ, (n : ℕ∞) ≤ N ∧ t = (n : ℝ)}

/-- **Dates.** `T ⊆ ℝ₊` contains `0` and is either a set of consecutive nonnegative integers or an
interval of nonnegative numbers.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version)][dejarnette2020time]. -/
def IsDateSet (T : Set ℝ) : Prop :=
  0 ∈ T ∧ T ⊆ Set.Ici 0 ∧ (IsDiscreteDates T ∨ T.OrdConnected)

/-- **Rich outcomes in discrete time.** For every date `t` that is neither the least nor the
greatest element of `T` (so `t - 1, t + 1 ∈ T` in discrete time), getting the best prize `b` at
`t + 1` is strictly better than getting the worst prize `w` at `t - 1`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version, δ_(b,t+1) ≻
δ_(w,t−1))][dejarnette2020time]. -/
def HasRichOutcomes (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (xb xw : Set.Icc w b) (tHi tLo : T), (xb : ℝ) = b → (xw : ℝ) = w →
    (tHi : ℝ) - 1 = (tLo : ℝ) + 1 → (∃ s ∈ T, s < (tLo : ℝ) + 1) → (∃ s ∈ T, (tHi : ℝ) - 1 < s) →
      StrictPref R (sure xb tHi) (sure xw tLo)

/-! ### Time lotteries -/

/-- **Time lottery.** `p` is a time lottery with prize `x` if every dated prize in its support
pays `x`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 4 of the accepted version)][dejarnette2020time]. -/
def IsTimeLottery (x : Set.Icc w b) (p : Lottery w b T) : Prop :=
  ∀ o ∈ p.weights.support, o.1 = x

/-- **Mean date** `t̄ = ∑_τ p(x, τ) τ` of a lottery.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, p. 5 of the accepted version, Definition
1)][dejarnette2020time]. -/
noncomputable def meanDate (p : Lottery w b T) : ℝ :=
  p.weights.sum fun o r => r * (o.2 : ℝ)

/-- **Risk seeking over time lotteries (RSTL).** For every prize `x` and every time lottery `p`
with prize `x` whose mean date `t̄` is a date, `δ_(x,t̄) ≾ p`.

The source states RSTL for every time lottery, with `δ_(x,t̄)` the sure lottery at the mean date;
that lottery is defined only when `t̄ ∈ T`, which can fail in discrete time, so the condition is
asked for those time lotteries.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 2, pp. 4–5 of the accepted version, Definition
1)][dejarnette2020time]; the restriction to `t̄ ∈ T` is the reading here. -/
def RiskSeekingOverTimeLotteries (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (x : Set.Icc w b) (p : Lottery w b T), IsTimeLottery x p →
    ∀ h : meanDate p ∈ T, R p (sure x ⟨meanDate p, h⟩)

/-- **Stochastic impatience.** For dates `t₁ < t₂` and prizes `x₁ > x₂`,
`½ δ_(x₁,t₁) + ½ δ_(x₂,t₂) ≿ ½ δ_(x₁,t₂) + ½ δ_(x₂,t₁)`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 9 of the accepted version, Definition
2)][dejarnette2020time]. -/
def StochasticImpatience (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (t₁ t₂ : T) (x₁ x₂ : Set.Icc w b), t₁ < t₂ → x₂ < x₁ →
    R (half (sure x₁ t₁) (sure x₂ t₂)) (half (sure x₁ t₂) (sure x₂ t₁))

/-! ### Axioms -/

/-- **Axiom 1 (Outcome Monotonicity).** If `x > y` then `δ_(x,s) ≻ δ_(y,s)`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 9 of the accepted version, Axiom 1)][dejarnette2020time]. -/
def OutcomeMonotone (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (x y : Set.Icc w b) (s : T), y < x → StrictPref R (sure x s) (sure y s)

/-- **Axiom 2 (Impatience).** If `t < s` then `δ_(x,t) ≻ δ_(x,s)`.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 9 of the accepted version, Axiom 2)][dejarnette2020time]. -/
def Impatient (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (x : Set.Icc w b) (t s : T), t < s → StrictPref R (sure x t) (sure x s)

/-- **Axiom 3 (No Future Bias).** For `t < s` and `τ > 0` with `t + τ, s + τ ∈ T`,
`δ_(x,t) ∼ δ_(y,s)` (each weakly preferred to the other) implies `δ_(x,t+τ) ≾ δ_(y,s+τ)`.

The accepted version prints the conclusion as `δ_(x,t+τ) ≾ δ_(y,t+τ)`; the conclusion here, with
`s + τ`, is the form the source uses in the representation that follows the axioms
(`U(x, t) = U(y, s)` implies `U(x, t + τ) ≤ U(y, s + τ)`), as on the page.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 10 of the accepted version, Axiom 3 and the representation
(3))][dejarnette2020time]. -/
def NoFutureBias (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ (x y : Set.Icc w b) (t s : T) (τ : ℝ) (ht : (t : ℝ) + τ ∈ T) (hs : (s : ℝ) + τ ∈ T),
    t < s → 0 < τ → R (sure x t) (sure y s) → R (sure y s) (sure x t) →
      R (sure y ⟨_, hs⟩) (sure x ⟨_, ht⟩)

/-- **Axiom 5 (Continuity).** For every `p`, the sets `{q : p ≿ q}` and `{q : q ≿ p}` are closed
in the topology of weak convergence.

Source: [P. DeJarnette, D. Dillenberger, D. Gottlieb and P. Ortoleva, *Time lotteries and
stochastic impatience* (Section 3, p. 10 of the accepted version, Axiom 5)][dejarnette2020time]. -/
def IsContinuousPreference (R : Lottery w b T → Lottery w b T → Prop) : Prop :=
  ∀ p, @IsClosed _ (weakTopology w b T) {q | R p q} ∧ @IsClosed _ (weakTopology w b T) {q | R q p}

/-! ### Basic facts -/

/- A degenerate lottery is a time lottery with its prize.

Source: derived here. -/
theorem isTimeLottery_sure (x : Set.Icc w b) (t : T) : IsTimeLottery x (sure x t) := by
  intro o ho
  classical
  simp only [sure, StdSimplex.weights_single, Finsupp.mem_support_iff, Finsupp.single_apply,
    ne_eq, ite_eq_right_iff, one_ne_zero, imp_false, not_not] at ho
  rw [← ho]

/- The mean date of a degenerate lottery is its date.

Source: derived here. -/
theorem meanDate_sure (x : Set.Icc w b) (t : T) : meanDate (sure x t) = t := by
  simp [meanDate, sure, StdSimplex.weights_single]

end MathlibExt.Economics.ExpectedUtility.TimeLotteries

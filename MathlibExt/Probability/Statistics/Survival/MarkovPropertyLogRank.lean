/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.Survival.LogRank
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Log-rank tests of the Markov property in multi-state models

Subjects `i = 1, …, n` follow a multi-state process `X_i(t)` and are observed under right
censoring. For a start time `s` and a state `j`, the subjects under observation at `s` split into
the group in state `j` at `s` and the rest. Under a Markov process the intensity of each
transition `l → m` after `s` does not depend on this group, so a log-rank statistic comparing the
two groups tests the Markov property (Titman and Putter 2022, §3.1, Equation (3.1)):

  `U_s^{(j)}(l, m) = ∑ᵢ ∫ₛ^τ (δᵢ^{(j)}(s) - ∑ₖ δₖ^{(j)}(s) Yₖₗ(t) / ∑ₖ Yₖₗ(t)) dNᵢ^{(lm)}(t)`,

where `δᵢ^{(j)}(s) = 1{Xᵢ(s) = j}`, `Yᵢₗ(t) = 1{Xᵢ(t-) = l} Yᵢ(t)` is the at-risk indicator of
the transition `l → m`, `Nᵢ^{(lm)}` counts the observed `l → m` transitions of subject `i`, and
`τ` is the end of follow-up.

This file defines, for a finite sample,

* `Sample`: the paths of the `n` subjects and their right-censoring times;
* `Sample.logRankStatistic`: the local statistic `U_s^{(j)}(l, m)`;
* `Sample.logRankVariance`: its variance estimate, the sum over the distinct transition times
  `t₍ₖ₎ ≥ s` of the tied log-rank variance terms (`LogRank.tiedLogRankVarianceTerm`), which is
  `∑ₖ nₖ₁ (nₖ - nₖ₁) / nₖ²` when one transition occurs at each time
  (`Sample.logRankVariance_eq_of_noTies`);
* `Sample.logRankCovariance`: the covariance estimate of `U_s^{(j)}` and `U_{s'}^{(j)}`,
  `∑_{t₍ₖ₎ ≥ s'} (nₖ¹¹ nₖ⁰⁰ - nₖ⁰¹ nₖ¹⁰) / nₖ²` for `s ≤ s'` (Equation (3.2) and the estimate
  after it), which at `s' = s` is the variance estimate when one transition occurs at each time
  (`Sample.logRankCovariance_self`);
* `Sample.standardizedLogRank`, `Sample.localChiSquare`, `Sample.supStatistic` and
  `Sample.integratedStatistic`: the standardized statistic `Ūₛ^{(j)}(l, m) = Uₛ^{(j)} / Var^{1/2}`,
  the local chi-squared statistic over a set of transitions, and the global statistics
  `sup_{s ∈ [t₀, t_max]} |Ūₛ^{(j)}(l, m)|` and `∫_{t₀}^{t_max} w(s) |Ūₛ^{(j)}(l, m)| ds` (§3.2).

If every subject under observation at `s` is in the same group, both `U_s^{(j)}(l, m)` and its
variance estimate vanish (`Sample.logRankStatistic_eq_zero_of_forall_in_group`,
`Sample.logRankVariance_eq_zero_of_forall_in_group` and their versions for the other group).

## Conventions

The state space `S` is an arbitrary type, and a path is an arbitrary function `ℝ → S`. The left
limit `Xᵢ(t-) = l` is read for the discrete topology on states: the path equals `l` on an interval
`(t - ε, t)`. Subject `i` is under observation at the times `t ≤ Cᵢ`, so `Yᵢ(t) = 1{t ≤ Cᵢ}`, and
its observed `l → m` transitions are the times `t ≤ Cᵢ` with `Xᵢ(t-) = l` and `Xᵢ(t) = m`, for
`l ≠ m`. No transition is observed after the end of follow-up `τ = maxᵢ Cᵢ`, so the integral up to
`τ` is the sum over the observed transitions at times `t ≥ s`. The sums are `finsum`s: they are the
finite sums when the transition times are finitely many, as for paths with finitely many jumps,
and `0` otherwise. Divisions by zero give `0`, and so does a square root of a negative number.

The asymptotic claims of the source (asymptotic normality and independence of the standardized
statistics of eligible transitions, and the Gaussian limit of the process `s ↦ Ūₛ^{(j)}(l, m)`)
are not formalized here.

## References

* A. C. Titman and H. Putter, *General tests of the Markov property in multi-state models*,
  Biostatistics 23(2) (2022), 380–396, doi:10.1093/biostatistics/kxaa030, §§3.1–3.3.
-/

@[expose] public section

set_option autoImplicit false

namespace MathlibExt.Probability.Statistics.MarkovPropertyLogRank

open Filter Finset
open scoped Topology

/-- **Multi-state event-history data**: `n` subjects of a multi-state process with states in `S`,
observed under right censoring. Subject `i` follows the path `t ↦ path i t`, its state `Xᵢ(t)` at
time `t`, and is under observation at the times `t ≤ censoring i`. -/
structure Sample (n : ℕ) (S : Type*) where
  /-- The path of subject `i`: its state `Xᵢ(t)` at each time `t`. -/
  path : Fin n → ℝ → S
  /-- The right-censoring time `Cᵢ` of subject `i`: it is under observation at the times
  `t ≤ Cᵢ`. -/
  censoring : Fin n → ℝ

namespace Sample

variable {S : Type*} {n : ℕ} (D : Sample n S)

/-- `Xᵢ(t-) = l`: the path of subject `i` takes the value `l` at every time of some interval
`(t - ε, t)` with `ε > 0`. For the discrete topology on states, this says that the left limit of
the path at `t` is `l`. -/
def StateBefore (i : Fin n) (t : ℝ) (l : S) : Prop :=
  ∀ᶠ u in 𝓝[<] t, D.path i u = l

/-- **The at-risk indicator** `Yᵢₗ(t) = 1{Xᵢ(t-) = l} Yᵢ(t)` of the transitions out of `l`, as a
proposition: subject `i` is in state `l` just before `t` (`StateBefore`) and under observation at
`t`, that is, `t ≤ Cᵢ`. -/
def IsAtRisk (l : S) (i : Fin n) (t : ℝ) : Prop :=
  D.StateBefore i t l ∧ t ≤ D.censoring i

/-- **The observed `l → m` transition times** of subject `i`, the jump times of its counting
process `Nᵢ^{(lm)}`: the times `t ≤ Cᵢ` at which it is in state `l` just before `t` and in state
`m` at `t`, for `l ≠ m`. For `l = m` the set is empty. -/
def transitionTimes (l m : S) (i : Fin n) : Set ℝ :=
  {t | l ≠ m ∧ D.StateBefore i t l ∧ D.path i t = m ∧ t ≤ D.censoring i}

/-- **The distinct observed `l → m` transition times** `t₍ₖ₎` of the sample: the times at which
some subject makes an observed `l → m` transition. -/
def allTransitionTimes (l m : S) : Set ℝ :=
  ⋃ i, D.transitionTimes l m i

open scoped Classical in
/-- **The group indicator** `δᵢ^{(j)}(s) = 1{Xᵢ(s) = j}` of subject `i`: `1` if it is in state `j`
at time `s`, and `0` otherwise. -/
noncomputable def groupIndicator (j : S) (s : ℝ) (i : Fin n) : ℝ :=
  if D.path i s = j then 1 else 0

open scoped Classical in
/-- **The number at risk** `n(t) = ∑ᵢ Yᵢₗ(t)` for the transitions out of `l` at time `t`. -/
noncomputable def riskCount (l : S) (t : ℝ) : ℕ :=
  #{i | D.IsAtRisk l i t}

open scoped Classical in
/-- **The number at risk in the group** `n₁(t) = ∑ᵢ Yᵢₗ(t) δᵢ^{(j)}(s)`: the subjects at risk for
the transitions out of `l` at time `t` that were in state `j` at time `s`. -/
noncomputable def groupRiskCount (j : S) (s : ℝ) (l : S) (t : ℝ) : ℕ :=
  #{i | D.path i s = j ∧ D.IsAtRisk l i t}

open scoped Classical in
/-- **The number of observed `l → m` transitions at time `t`**, `d(t) = ∑ᵢ ΔNᵢ^{(lm)}(t)`. -/
noncomputable def transitionCount (l m : S) (t : ℝ) : ℕ :=
  #{i | t ∈ D.transitionTimes l m i}

/-- **The log-rank statistic for the Markov property** (Titman and Putter 2022, Equation (3.1)):
for a start time `s`, a state `j` and a transition `l → m`,

  `U_s^{(j)}(l, m) = ∑ᵢ ∫ₛ^τ (δᵢ^{(j)}(s) - ∑ₖ δₖ^{(j)}(s) Yₖₗ(t) / ∑ₖ Yₖₗ(t)) dNᵢ^{(lm)}(t)`,

the sum, over the subjects `i` and their observed `l → m` transitions at times `t ≥ s`, of the
group indicator `δᵢ^{(j)}(s)` minus the fraction of the subjects at risk at `t` that were in state
`j` at `s`. It compares the `l → m` transitions after `s` of the subjects in state `j` at `s` with
those of the other subjects under observation at `s`. -/
noncomputable def logRankStatistic (j : S) (s : ℝ) (l m : S) : ℝ :=
  ∑ i, ∑ᶠ t ∈ D.transitionTimes l m i ∩ Set.Ici s,
    (D.groupIndicator j s i - (D.groupRiskCount j s l t : ℝ) / D.riskCount l t)

/-- **The variance estimate of the log-rank statistic for the Markov property**: the sum, over the
distinct observed `l → m` transition times `t₍ₖ₎ ≥ s`, of the tied log-rank variance term
`dₖ nₖ₁ (nₖ - nₖ₁) (nₖ - dₖ) / (nₖ² (nₖ - 1))`, or `0` when `nₖ ≤ 1`
(`LogRank.tiedLogRankVarianceTerm`), where
`nₖ = ∑ᵢ Yᵢₗ(t₍ₖ₎)`, `nₖ₁ = ∑ᵢ Yᵢₗ(t₍ₖ₎) δᵢ^{(j)}(s)` and `dₖ` is the number of `l → m` transitions
at `t₍ₖ₎`. When one transition occurs at each such time, it is
`∑_{t₍ₖ₎ ≥ s} nₖ₁ (nₖ - nₖ₁) / nₖ²` (Titman and Putter 2022, Equation (3.3);
`logRankVariance_eq_of_noTies`). -/
noncomputable def logRankVariance (j : S) (s : ℝ) (l m : S) : ℝ :=
  ∑ᶠ t ∈ D.allTransitionTimes l m ∩ Set.Ici s,
    LogRank.tiedLogRankVarianceTerm (D.riskCount l t) (D.groupRiskCount j s l t)
      (D.transitionCount l m t)

open scoped Classical in
/-- **The joint numbers at risk** `nᵃᵇ(t)`: the subjects at risk for the transitions out of `l` at
time `t` with `δ^{(j)}(s) = a` and `δ^{(j)}(s') = b`, reading `true` as `1`. -/
noncomputable def jointRiskCount (j : S) (s s' : ℝ) (a b : Bool) (l : S) (t : ℝ) : ℕ :=
  #{i | (D.path i s = j ↔ a = true) ∧ (D.path i s' = j ↔ b = true) ∧ D.IsAtRisk l i t}

/-- **The covariance estimate of the log-rank statistics** `U_s^{(j)}(l, m)` and
`U_{s'}^{(j)}(l, m)` (Titman and Putter 2022, the estimate following Equation (3.2)): for
`s ≤ s'`,

  `∑_{t₍ₖ₎ ≥ s'} (nₖ¹¹ nₖ⁰⁰ - nₖ⁰¹ nₖ¹⁰) / nₖ²`,

over the distinct observed `l → m` transition times `t₍ₖ₎ ≥ s'`, where `nₖᵃᵇ` counts the subjects
at risk at `t₍ₖ₎` with `δ^{(j)}(s) = a` and `δ^{(j)}(s') = b` (`jointRiskCount`) and `nₖ` all those
at risk. The sum runs over `t₍ₖ₎ ≥ max s s'`, so the definition is symmetric in `s` and `s'`. -/
noncomputable def logRankCovariance (j : S) (s s' : ℝ) (l m : S) : ℝ :=
  ∑ᶠ t ∈ D.allTransitionTimes l m ∩ Set.Ici (max s s'),
    ((D.jointRiskCount j s s' true true l t : ℝ) * D.jointRiskCount j s s' false false l t -
        (D.jointRiskCount j s s' false true l t : ℝ) * D.jointRiskCount j s s' true false l t) /
      (D.riskCount l t : ℝ) ^ 2

/-- **The standardized log-rank statistic** `Ūₛ^{(j)}(l, m) = Uₛ^{(j)}(l, m) / Var(Uₛ^{(j)})^{1/2}`,
with the variance estimate `logRankVariance` (Titman and Putter 2022, §3.1). It is `0` when the
variance estimate is `0`. -/
noncomputable def standardizedLogRank (j : S) (s : ℝ) (l m : S) : ℝ :=
  D.logRankStatistic j s l m / √(D.logRankVariance j s l m)

/-- **The local chi-squared statistic** at `(s, j)` over a finite set `E` of transitions `l → m`:
`∑_{(l, m) ∈ E} Ūₛ^{(j)}(l, m)²` (Titman and Putter 2022, §3.1). -/
noncomputable def localChiSquare (j : S) (s : ℝ) (E : Finset (S × S)) : ℝ :=
  ∑ e ∈ E, D.standardizedLogRank j s e.1 e.2 ^ 2

/-- **The supremum statistic** of the global test of the transition `l → m`:
`sup_{s ∈ [t₀, t_max]} |Ūₛ^{(j)}(l, m)|` (Titman and Putter 2022, §3.2). As a supremum in `ℝ`, it
is `0` when these values are unbounded or `t_max < t₀`. -/
noncomputable def supStatistic (j : S) (l m : S) (t₀ tmax : ℝ) : ℝ :=
  ⨆ s ∈ Set.Icc t₀ tmax, |D.standardizedLogRank j s l m|

/-- **The weighted integral statistic** of the global test of the transition `l → m`:
`∫_{t₀}^{t_max} w(s) |Ūₛ^{(j)}(l, m)| ds` for a weight function `w` (Titman and Putter 2022, §3.2;
`w = 1` gives the unweighted integral). It is `0` when the integrand is not integrable. -/
noncomputable def integratedStatistic (j : S) (l m : S) (w : ℝ → ℝ) (t₀ tmax : ℝ) : ℝ :=
  ∫ s in t₀..tmax, w s * |D.standardizedLogRank j s l m|

/-! ### Basic properties -/

/-- A subject making an observed `l → m` transition at time `t` is at risk for the transitions
out of `l` at `t`. -/
theorem isAtRisk_of_mem_transitionTimes {l m : S} {i : Fin n} {t : ℝ}
    (h : t ∈ D.transitionTimes l m i) : D.IsAtRisk l i t :=
  ⟨h.2.1, h.2.2.2⟩

/-- The number at risk in the group is at most the number at risk. -/
theorem groupRiskCount_le_riskCount (j : S) (s : ℝ) (l : S) (t : ℝ) :
    D.groupRiskCount j s l t ≤ D.riskCount l t := by
  classical
  unfold groupRiskCount riskCount
  exact card_le_card fun i hi => by simp only [mem_filter, mem_univ, true_and] at hi ⊢; exact hi.2

/-- A single failure at a risk set of `Y` subjects, `Y₁ ≤ Y` of them in the group, gives the tied
log-rank variance term `Y₁ (Y - Y₁) / Y²` for every `Y`, including `Y ≤ 1`, where both are `0`. -/
theorem tiedLogRankVarianceTerm_one_eq {Y Y₁ : ℕ} (h₁ : Y₁ ≤ Y) :
    LogRank.tiedLogRankVarianceTerm Y Y₁ 1 = (Y₁ : ℝ) * ((Y : ℝ) - Y₁) / (Y : ℝ) ^ 2 := by
  rcases Nat.lt_or_ge 1 Y with hY | hY
  · exact LogRank.tiedLogRankVarianceTerm_one hY h₁
  · have h0 : LogRank.tiedLogRankVarianceTerm Y Y₁ 1 = 0 := by
      unfold LogRank.tiedLogRankVarianceTerm; simp [hY]
    rw [h0]
    interval_cases Y <;> interval_cases Y₁ <;> simp

/-- **The variance estimate without ties** (Titman and Putter 2022, Equation (3.3)): when one
`l → m` transition occurs at each distinct transition time `t₍ₖ₎ ≥ s`, the variance estimate is
`∑_{t₍ₖ₎ ≥ s} nₖ₁ (nₖ - nₖ₁) / nₖ²`. -/
theorem logRankVariance_eq_of_noTies (j : S) (s : ℝ) (l m : S)
    (hties : ∀ t ∈ D.allTransitionTimes l m ∩ Set.Ici s, D.transitionCount l m t = 1) :
    D.logRankVariance j s l m =
      ∑ᶠ t ∈ D.allTransitionTimes l m ∩ Set.Ici s,
        (D.groupRiskCount j s l t : ℝ) * ((D.riskCount l t : ℝ) - D.groupRiskCount j s l t) /
          (D.riskCount l t : ℝ) ^ 2 := by
  unfold logRankVariance
  refine finsum_mem_congr rfl fun t ht => ?_
  rw [hties t ht, tiedLogRankVarianceTerm_one_eq (D.groupRiskCount_le_riskCount j s l t)]

/-- The joint numbers at risk at `s' = s`: those with equal group indicators are the numbers at
risk in each group. -/
theorem jointRiskCount_self (j : S) (s : ℝ) (l : S) (t : ℝ) :
    D.jointRiskCount j s s true true l t = D.groupRiskCount j s l t ∧
      D.jointRiskCount j s s false false l t = D.riskCount l t - D.groupRiskCount j s l t ∧
      D.jointRiskCount j s s false true l t = 0 ∧ D.jointRiskCount j s s true false l t = 0 := by
  classical
  unfold jointRiskCount groupRiskCount riskCount
  refine ⟨?_, ?_, ?_, ?_⟩
  · congr 1; ext i; simp
  · have key :
        #(filter (fun i => (D.path i s = j ↔ false = true) ∧ (D.path i s = j ↔ false = true) ∧
            D.IsAtRisk l i t) univ) +
          #(filter (fun i => D.path i s = j ∧ D.IsAtRisk l i t) univ) =
          #(filter (fun i => D.IsAtRisk l i t) univ) := by
      rw [← card_union_of_disjoint]
      · congr 1; ext i; simp only [mem_union, mem_filter, mem_univ, true_and]; tauto
      · rw [disjoint_filter]
        intro i _ h1 h2
        simp only [Bool.false_eq_true, iff_false, and_self_left] at h1
        exact h1.1 h2.1
    omega
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ h
    simp only [Bool.false_eq_true, iff_false, iff_true] at h
    exact h.1 h.2.1
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro i _ h
    simp only [iff_true, Bool.false_eq_true, iff_false] at h
    exact h.2.1 h.1

/-- **The covariance estimate at `s' = s` is the variance estimate** (Titman and Putter 2022,
§3.3): when one `l → m` transition occurs at each distinct transition time `t₍ₖ₎ ≥ s`, the
covariance estimate of `U_s^{(j)}(l, m)` with itself is its variance estimate. -/
theorem logRankCovariance_self (j : S) (s : ℝ) (l m : S)
    (hties : ∀ t ∈ D.allTransitionTimes l m ∩ Set.Ici s, D.transitionCount l m t = 1) :
    D.logRankCovariance j s s l m = D.logRankVariance j s l m := by
  rw [D.logRankVariance_eq_of_noTies j s l m hties]
  unfold logRankCovariance
  rw [max_self]
  refine finsum_mem_congr rfl fun t _ => ?_
  obtain ⟨h11, h00, h01, h10⟩ := D.jointRiskCount_self j s l t
  rw [h11, h00, h01, h10, Nat.cast_sub (D.groupRiskCount_le_riskCount j s l t)]
  ring

/-- If every subject under observation at `s` is in state `j` at `s`, then at each time `t ≥ s`
the number at risk in the group is the number at risk. -/
theorem groupRiskCount_eq_riskCount_of_forall_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s = j) (l : S) {t : ℝ} (ht : s ≤ t) :
    D.groupRiskCount j s l t = D.riskCount l t := by
  classical
  unfold groupRiskCount riskCount
  congr 1; ext i
  simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
  exact fun hi => hj i (ht.trans hi.2)

/-- If no subject under observation at `s` is in state `j` at `s`, then at each time `t ≥ s` the
number at risk in the group is `0`. -/
theorem groupRiskCount_eq_zero_of_forall_not_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s ≠ j) (l : S) {t : ℝ} (ht : s ≤ t) :
    D.groupRiskCount j s l t = 0 := by
  classical
  unfold groupRiskCount
  rw [card_eq_zero, filter_eq_empty_iff]
  exact fun i _ hi => hj i (ht.trans hi.2.2) hi.1

/-- **The statistic vanishes when every subject under observation at `s` is in state `j`**: then
both groups are not represented, and `U_s^{(j)}(l, m) = 0`. -/
theorem logRankStatistic_eq_zero_of_forall_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s = j) (l m : S) :
    D.logRankStatistic j s l m = 0 := by
  unfold logRankStatistic
  refine sum_eq_zero fun i _ => ?_
  refine (finsum_mem_congr rfl fun t ht => ?_).trans (finsum_mem_zero _)
  obtain ⟨htr, hst⟩ := ht
  have hst : s ≤ t := hst
  have hrisk := D.isAtRisk_of_mem_transitionTimes htr
  have hpos : 0 < D.riskCount l t := by
    classical
    unfold riskCount
    exact card_pos.2 ⟨i, by simpa using hrisk⟩
  rw [D.groupRiskCount_eq_riskCount_of_forall_in_group hj l hst,
    div_self (by exact_mod_cast hpos.ne')]
  simp [groupIndicator, hj i (hst.trans hrisk.2)]

/-- **The statistic vanishes when no subject under observation at `s` is in state `j`**:
`U_s^{(j)}(l, m) = 0`. -/
theorem logRankStatistic_eq_zero_of_forall_not_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s ≠ j) (l m : S) :
    D.logRankStatistic j s l m = 0 := by
  unfold logRankStatistic
  refine sum_eq_zero fun i _ => ?_
  refine (finsum_mem_congr rfl fun t ht => ?_).trans (finsum_mem_zero _)
  obtain ⟨htr, hst⟩ := ht
  have hst : s ≤ t := hst
  have hrisk := D.isAtRisk_of_mem_transitionTimes htr
  rw [D.groupRiskCount_eq_zero_of_forall_not_in_group hj l hst]
  simp [groupIndicator, hj i (hst.trans hrisk.2)]

/-- **The variance estimate vanishes when every subject under observation at `s` is in state
`j`**. -/
theorem logRankVariance_eq_zero_of_forall_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s = j) (l m : S) :
    D.logRankVariance j s l m = 0 := by
  unfold logRankVariance
  refine (finsum_mem_congr rfl fun t ht => ?_).trans (finsum_mem_zero _)
  rw [D.groupRiskCount_eq_riskCount_of_forall_in_group hj l ht.2]
  unfold LogRank.tiedLogRankVarianceTerm
  split_ifs <;> simp

/-- **The variance estimate vanishes when no subject under observation at `s` is in state `j`**. -/
theorem logRankVariance_eq_zero_of_forall_not_in_group {j : S} {s : ℝ}
    (hj : ∀ i, s ≤ D.censoring i → D.path i s ≠ j) (l m : S) :
    D.logRankVariance j s l m = 0 := by
  unfold logRankVariance
  refine (finsum_mem_congr rfl fun t ht => ?_).trans (finsum_mem_zero _)
  rw [D.groupRiskCount_eq_zero_of_forall_not_in_group hj l ht.2]
  unfold LogRank.tiedLogRankVarianceTerm
  split_ifs <;> simp

end Sample

end MathlibExt.Probability.Statistics.MarkovPropertyLogRank

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Algebra.Order.Group
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Tactic.Positivity

/-!
# Method of Equal Shares

Reachable and terminal states of Method of Equal Shares, and existence and priceability
of its outputs for finite candidates, a finite nonempty electorate and `1 ≤ k ≤ |C|`.

Sources: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
arXiv:1911.11747 (Rule X and priceability); D. Peters, G. Pierczyński and P. Skowron,
*Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021,
arXiv:2008.13276 (Method of Equal Shares).
-/

@[expose] public section

namespace MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

open scoped BigOperators

/-- The supporters of `c` can pay its unit cost from their remaining budgets. -/
def IsMESAffordable {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (c : C) : Prop :=
  1 ≤ ∑ i, if c ∈ A i then b i else 0

/-- The least nonnegative cap at which the supporters pay exactly one unit. -/
def IsMESPrice {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (c : C) (ρ : ℝ) : Prop :=
  IsLeast {r : ℝ | 0 ≤ r ∧ (∑ i, if c ∈ A i then min (b i) r else 0) = 1} ρ

/-- One MES round at selected set `W` and balances `b`: `c` is unselected (`c ∉ W`) and
affordable (`IsMESAffordable A b c`), `ρ` is its MES price (`IsMESPrice A b c ρ`), and
`ρ ≤ r` for every unselected affordable candidate `d` and every MES price `r` of `d`, so `c`
minimizes the price over the unselected affordable candidates; ties are allowed. -/
def IsMESStep {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) (b : V → ℝ)
    (c : C) (ρ : ℝ) : Prop :=
  c ∉ W ∧ IsMESAffordable A b c ∧ IsMESPrice A b c ρ ∧
    ∀ d : C, d ∉ W → IsMESAffordable A b d →
      ∀ r : ℝ, IsMESPrice A b d r → ρ ≤ r

/-- Reachable MES states. The empty selection with every voter's balance equal to `k / |V|`
is reachable; if `(W, b)` is reachable and `IsMESStep A W b c ρ`, then `(insert c W, b')` is
reachable, where `b' i = b i - min (b i) ρ` for each supporter `i` of `c` (`c ∈ A i`) and
`b' i = b i` for every other voter. -/
inductive IsMESRun {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) : Finset C → (V → ℝ) → Prop
  | initial : IsMESRun A k ∅ (fun _ => (k : ℝ) / Fintype.card V)
  | step {W : Finset C} {b : V → ℝ} {c : C} {ρ : ℝ}
      (hRun : IsMESRun A k W b) (hStep : IsMESStep A W b c ρ) :
      IsMESRun A k (insert c W)
        (fun i => b i - if c ∈ A i then min (b i) ρ else 0)

/-- A terminal MES output: `W` is an MES output if there is a balance vector `b` with
`IsMESRun A k W b` (so `(W, b)` is reachable) at which no candidate outside `W` is
affordable. -/
def IsMESOutput {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (W : Finset C) : Prop :=
  ∃ b : V → ℝ, IsMESRun A k W b ∧
    ∀ c : C, c ∉ W → ¬ IsMESAffordable A b c

private theorem exists_price {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (hb : ∀ i, 0 ≤ b i) (c : C)
    (hc : IsMESAffordable A b c) : ∃ ρ, IsMESPrice A b c ρ := by
  classical
  let B : ℝ := ∑ i, b i
  let f : ℝ → ℝ := fun r => ∑ i, if c ∈ A i then min (b i) r else 0
  have hB : 0 ≤ B := Finset.sum_nonneg (fun i _ => hb i)
  have hiB (i : V) : b i ≤ B := Finset.single_le_sum (fun j _ => hb j) (Finset.mem_univ i)
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    by_cases hi : c ∈ A i
    · simpa [hi] using (continuous_const.min continuous_id : Continuous (fun r : ℝ => min (b i) r))
    · simp only [hi, ite_false]
      exact continuous_const
  have hf0 : f 0 = 0 := by simp [f, min_eq_right (hb _)]
  have hfB : f B = ∑ i, if c ∈ A i then b i else 0 := by
    simp only [f, min_eq_left (hiB _)]
  obtain ⟨r, hr, hfr⟩ := intermediate_value_Icc hB hf.continuousOn
    (show 1 ∈ Set.Icc (f 0) (f B) from ⟨by rw [hf0]; norm_num, by rw [hfB]; exact hc⟩)
  let S : Set ℝ := {r | 0 ≤ r ∧ f r = 1}
  have hS : IsClosed S := (isClosed_le continuous_const continuous_id).inter
    (isClosed_eq hf continuous_const)
  exact ⟨sInf S, hS.isLeast_csInf ⟨r, hr.1, hfr⟩ ⟨0, fun _ h => h.1⟩⟩

/-- If the supporters can raise at least one unit at a nonnegative trial cap,
then their unique least exact cap exists and is no greater than the trial.
Equality is allowed, in particular at a plateau of the capped sum.

Derived here by locating an exact cap between zero and the trial cap and
using the existing least-price witness.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, Eq. (1). -/
theorem exists_mesPrice_le {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (b : V → ℝ) (hb : ∀ i, 0 ≤ b i) (c : C) {r : ℝ} (hr : 0 ≤ r)
    (h : 1 ≤ ∑ i, if c ∈ A i then min (b i) r else 0) :
    IsMESAffordable A b c ∧ ∃ ρ, IsMESPrice A b c ρ ∧ ρ ≤ r := by
  let f : ℝ → ℝ := fun u => ∑ i, if c ∈ A i then min (b i) u else 0
  have ha : IsMESAffordable A b c := h.trans (Finset.sum_le_sum fun i _ => by
    split_ifs <;> first | exact min_le_left _ _ | exact le_rfl)
  obtain ⟨ρ, hρ⟩ := exists_price A b hb c ha
  have hf : Continuous f := by
    apply continuous_finsetSum
    intro i _
    by_cases hi : c ∈ A i
    · simpa only [hi, ite_true] using
        (continuous_const.min continuous_id : Continuous (fun u : ℝ => min (b i) u))
    · simp only [hi, ite_false]
      exact continuous_const
  have hf0 : f 0 = 0 := by simp [f, min_eq_right (hb _)]
  obtain ⟨u, hu, hu'⟩ := intermediate_value_Icc hr hf.continuousOn
    (show 1 ∈ Set.Icc (f 0) (f r) from ⟨by rw [hf0]; norm_num, h⟩)
  exact ⟨ha, ρ, hρ, (hρ.2 ⟨hu.1, hu'⟩).trans hu.2⟩

private theorem exists_step {V C : Type*} [Fintype V] [Finite C] [DecidableEq C]
    (A : V → Finset C) (W : Finset C) (b : V → ℝ) (hb : ∀ i, 0 ≤ b i)
    (h : ∃ c, c ∉ W ∧ IsMESAffordable A b c) : ∃ c ρ, IsMESStep A W b c ρ := by
  classical
  let := Fintype.ofFinite C
  let S := {c : C // c ∉ W ∧ IsMESAffordable A b c}
  have hS : Nonempty S := by obtain ⟨c, hc⟩ := h; exact ⟨⟨c, hc⟩⟩
  let price : S → ℝ := fun c => Classical.choose (exists_price A b hb c c.property.2)
  have hp (c : S) : IsMESPrice A b c (price c) :=
    Classical.choose_spec (exists_price A b hb c c.property.2)
  obtain ⟨c, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset S) price
    (Finset.univ_nonempty_iff.mpr hS)
  refine ⟨c, price c, c.property.1, c.property.2, hp c, ?_⟩
  intro d hd ha r hr
  have heq : price ⟨d, hd, ha⟩ = r := (hp ⟨d, hd, ha⟩).unique hr
  rw [← heq]
  exact hmin ⟨d, hd, ha⟩ (Finset.mem_univ _)

private theorem run_nonneg {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) {W : Finset C} {b : V → ℝ}
    (h : IsMESRun A k W b) : ∀ i, 0 ≤ b i := by
  induction h with
  | initial => intro i; positivity
  | @step W b c ρ h hs ih =>
    intro i
    by_cases hi : c ∈ A i
    · simp only [hi, ite_true]
      exact sub_nonneg.mpr (min_le_left _ _)
    · simpa [hi] using ih i

/-- Every reachable balance is nonnegative: a voter cannot be charged
more than their remaining budget.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, payment update. -/
theorem IsMESRun.balance_nonneg {V C : Type*} [Fintype V] [DecidableEq C]
    {A : V → Finset C} {k : ℕ} {W : Finset C} {b : V → ℝ}
    (h : IsMESRun A k W b) : ∀ i, 0 ≤ b i := run_nonneg A k h

/-- The selected candidate's cap is bounded by any nonnegative trial cap at
which an unselected alternative can raise one unit. The bound is weak,
so it does not assume uniqueness of the minimizing candidate.

Derived here from least-price existence and the step's minimization.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, Eq. (1). -/
theorem IsMESStep.price_le_of_capped_sum_ge {V C : Type*} [Fintype V] [DecidableEq C]
    {A : V → Finset C} {W : Finset C} {b : V → ℝ} {c d : C} {ρ r : ℝ}
    (h : IsMESStep A W b c ρ) (hb : ∀ i, 0 ≤ b i) (hd : d ∉ W) (hr : 0 ≤ r)
    (hcap : 1 ≤ ∑ i, if d ∈ A i then min (b i) r else 0) : ρ ≤ r := by
  obtain ⟨ha, u, hu, hur⟩ := exists_mesPrice_le A b hb d hr hcap
  exact (h.2.2.2 d hd ha u hu).trans hur

private theorem exists_output {V C : Type*} [Fintype V] [Finite C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) : ∃ W, IsMESOutput A k W := by
  classical
  let := Fintype.ofFinite C
  let S := (Finset.univ : Finset (Finset C)).filter (fun W => ∃ b, IsMESRun A k W b)
  have hS : S.Nonempty := ⟨∅, by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, IsMESRun.initial⟩⟩
  obtain ⟨W, hW, hmax⟩ := Finset.exists_max_image S Finset.card hS
  obtain ⟨b, hb⟩ := (Finset.mem_filter.mp hW).2
  refine ⟨W, b, hb, ?_⟩
  intro c hc ha
  obtain ⟨d, ρ, hd⟩ := exists_step A W b (run_nonneg A k hb) ⟨c, hc, ha⟩
  have hm := hmax (insert d W) (by
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨_, IsMESRun.step hb hd⟩)
  rw [Finset.card_insert_of_notMem hd.1] at hm
  omega

private theorem run_payments {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] [DecidableEq C] (A : V → Finset C) (k : ℕ)
    {W : Finset C} {b : V → ℝ} (h : IsMESRun A k W b) :
    (W.card : ℝ) + ∑ i, b i = k ∧
    ∃ q : V → C → ℝ,
      (∀ i c, 0 ≤ q i c) ∧
      (∀ i, (∑ c, q i c) + b i = (k : ℝ) / Fintype.card V) ∧
      (∀ i c, c ∉ A i → q i c = 0) ∧
      (∀ c, ∑ i, q i c = if c ∈ W then 1 else 0) := by
  classical
  induction h with
  | initial =>
    have hn : (Fintype.card V : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    constructor
    · simp only [Finset.card_empty, Nat.cast_zero, zero_add, Finset.sum_const,
        Finset.card_univ, nsmul_eq_mul]
      field_simp
    · exact ⟨fun _ _ => 0, by simp⟩
  | @step W b c ρ h hs ih =>
    obtain ⟨htotal, q, hq, hrow, happ, hcol⟩ := ih
    have hr : 0 ≤ ρ := hs.2.2.1.1.1
    have hpay : (∑ i, if c ∈ A i then min (b i) ρ else 0) = 1 := hs.2.2.1.1.2
    have hb := run_nonneg A k h
    let δ : V → ℝ := fun i => if c ∈ A i then min (b i) ρ else 0
    have hδ (i : V) : 0 ≤ δ i := by
      dsimp [δ]
      split_ifs
      · exact le_min (hb i) hr
      · exact le_rfl
    let q' : V → C → ℝ := fun i d => q i d + if d = c then δ i else 0
    constructor
    · rw [Finset.card_insert_of_notMem hs.1, Nat.cast_add, Nat.cast_one,
        Finset.sum_sub_distrib, hpay]
      linarith
    refine ⟨q', ?_, ?_, ?_, ?_⟩
    · intro i d
      exact add_nonneg (hq i d) (by split_ifs <;> first | exact hδ i | exact le_rfl)
    · intro i
      simp only [q', Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      dsimp [δ]
      linarith [hrow i]
    · intro i d hd
      dsimp [q']
      rw [happ i d hd]
      by_cases hdc : d = c
      · subst d
        simp [δ, hd]
      · simp [hdc]
    · intro d
      by_cases hdc : d = c
      · subst d
        simp only [q', ite_true, Finset.sum_add_distrib, hcol, hs.1, ite_false,
          zero_add, Finset.mem_insert_self]
        exact hpay
      · simpa [q', hdc, Ne.symm hdc, Finset.mem_insert] using hcol d

/-- The number of selected candidates plus the total leftover budget is
exactly the initial budget `k`, at every reachable state.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2, footnote 8. -/
theorem IsMESRun.budget_conservation {V C : Type*} [Fintype V] [Nonempty V]
    [Finite C] [DecidableEq C] {A : V → Finset C} {k : ℕ} {W : Finset C} {b : V → ℝ}
    (h : IsMESRun A k W b) : (W.card : ℝ) + ∑ i, b i = k := by
  let := Fintype.ofFinite C
  exact (run_payments A k h).1

/-- Direct price system using the MES money units. Each voter starts with
`k / |V|` and each elected candidate costs one. At termination the supporters
of an unelected candidate have strictly less than one in total. Rescaling
all money by `|V| / k` for positive `k` gives the unit-voter-budget convention.

Source: Peters and Skowron, <https://arxiv.org/abs/1911.11747v3>, §2.2 and Proposition 2. -/
theorem IsMESOutput.raw_payments {V C : Type*} [Fintype V] [Nonempty V]
    [Fintype C] [DecidableEq C] {A : V → Finset C} {k : ℕ} {W : Finset C}
    (h : IsMESOutput A k W) : ∃ q : V → C → ℝ,
    (∀ i c, 0 ≤ q i c) ∧
    (∀ i, ∑ c, q i c ≤ (k : ℝ) / Fintype.card V) ∧
    (∀ i c, c ∉ A i → q i c = 0) ∧
    (∀ c, ∑ i, q i c = if c ∈ W then 1 else 0) ∧
    (∀ c, c ∉ W → ∑ i, (if c ∈ A i then (k : ℝ) / Fintype.card V - ∑ d, q i d else 0) < 1) := by
  obtain ⟨b, hrun, hstop⟩ := h
  obtain ⟨_, q, hnon, hrow, happ, hcol⟩ := run_payments A k hrun
  refine ⟨q, hnon, fun i => by linarith [hrow i, hrun.balance_nonneg i], happ, hcol, ?_⟩
  intro c hc
  have hbal (i : V) : (k : ℝ) / Fintype.card V - ∑ d, q i d = b i := by linarith [hrow i]
  simp only [hbal]
  exact lt_of_not_ge (hstop c hc)

private theorem run_empty {V C : Type*} [Fintype V] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hA : ∀ i, A i = ∅)
    {W : Finset C} {b : V → ℝ} (h : IsMESRun A k W b) : W = ∅ := by
  induction h with
  | initial => rfl
  | @step W b c ρ h hs ih =>
    have ha := hs.2.1
    simp only [IsMESAffordable, hA, Finset.notMem_empty, ite_false, Finset.sum_const_zero] at ha
    norm_num at ha

/-- **Existence and priceability of Method of Equal Shares outputs.** For finite candidates
and a finite, nonempty electorate, approval ballots `A` (possibly empty), and `1 ≤ k ≤ |C|`,
MES starts with no selected candidates and budget `k / |V|` per voter. Each candidate costs one.
A candidate outside the selected set is affordable exactly when its supporters' remaining
budgets sum to at least one. Its price is the least nonnegative `ρ` for which their capped
payments `min (b i) ρ` sum to one. Each round chooses an affordable candidate with minimum
price, adds it, and subtracts these payments from its supporters' budgets. Any minimizing
tie choice is allowed. The rule stops exactly when no unselected candidate is affordable.

A terminal output exists, and every such output has at most `k` members and is priceable
in the sense that `priceableCommittee` specifies: there are a common price `p > 0` and
nonnegative payments from voters to approved candidates such that each voter spends at most
one, each member receives `p`, each non-member receives zero, and the approving voters of each
non-member have combined remaining budget at most `p`. In particular, empty ballots give the
empty output. The nonempty-electorate assumption makes the initial budget division valid.
The voter types, ballots, and committee sets follow `resoluteApprovalCommittee`; MES may
return fewer than `k` candidates.

Sources: D. Peters and P. Skowron, *Proportionality and the Limits of Welfarism*, EC 2020,
arXiv:1911.11747 (Rule X and priceability); D. Peters, G. Pierczyński and P. Skowron,
*Proportional Participatory Budgeting with Additive Utilities*, NeurIPS 2021,
arXiv:2008.13276 (Method of Equal Shares). -/
public theorem exists_isMESOutput_and_priceable
    {V C : Type*} [Fintype V] [Nonempty V] [Fintype C] [DecidableEq C]
    (A : V → Finset C) (k : ℕ) (hk : 1 ≤ k) (hkC : k ≤ Fintype.card C) :
    (∃ W : Finset C, IsMESOutput A k W) ∧
      ∀ W : Finset C, IsMESOutput A k W →
        W.card ≤ k ∧
        (∃ (p : ℝ) (payment : V → C → ℝ),
          0 < p ∧
          (∀ (i : V) (c : C), 0 ≤ payment i c) ∧
          (∀ i : V, ∑ c : C, payment i c ≤ 1) ∧
          (∀ (i : V) (c : C), c ∉ A i → payment i c = 0) ∧
          (∀ c : C, c ∈ W → ∑ i : V, payment i c = p) ∧
          (∀ c : C, c ∉ W → ∑ i : V, payment i c = 0) ∧
          (∀ c : C, c ∉ W →
            ∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i),
              (1 - ∑ c' : C, payment i c') ≤ p)) ∧
        ((∀ i, A i = ∅) → W = ∅)
    := by
  classical
  have _ := hkC
  refine ⟨exists_output A k, ?_⟩
  intro W hW
  obtain ⟨b, hb, hstop⟩ := hW
  obtain ⟨htotal, q, hq, hrow, happ, hcol⟩ := run_payments A k hb
  have hbn := run_nonneg A k hb
  have hcard : W.card ≤ k := by
    have hn : 0 ≤ ∑ i, b i := Finset.sum_nonneg (fun i _ => hbn i)
    exact_mod_cast (show (W.card : ℝ) ≤ k by linarith)
  have hn : (0 : ℝ) < Fintype.card V := by exact_mod_cast Fintype.card_pos
  have hkR : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  let p : ℝ := Fintype.card V / (k : ℝ)
  have hp : 0 < p := div_pos hn hkR
  have hscale : p * ((k : ℝ) / Fintype.card V) = 1 := by
    dsimp [p]
    field_simp
  have hrow' (i : V) : (∑ c, p * q i c) + p * b i = 1 := by
    rw [← Finset.mul_sum, ← mul_add, hrow i, hscale]
  refine ⟨hcard, ⟨p, fun i c => p * q i c, hp, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun hA => run_empty A k hA hb⟩
  · intro i c
    exact mul_nonneg hp.le (hq i c)
  · intro i
    linarith [hrow' i, mul_nonneg hp.le (hbn i)]
  · intro i c hc
    change p * q i c = 0
    rw [happ i c hc, mul_zero]
  · intro c hc
    change (∑ i, p * q i c) = p
    rw [← Finset.mul_sum, hcol c, ite_eq_left hc, mul_one]
  · intro c hc
    change (∑ i, p * q i c) = 0
    rw [← Finset.mul_sum, hcol c, ite_eq_right hc, mul_zero]
  · intro c hc
    change (∑ i ∈ Finset.univ.filter (fun i : V => c ∈ A i),
      (1 - ∑ c' : C, p * q i c')) ≤ p
    have ha : (∑ i, if c ∈ A i then b i else 0) ≤ 1 :=
      le_of_lt (lt_of_not_ge (hstop c hc))
    have heq (i : V) : 1 - (∑ c', p * q i c') = p * b i := by linarith [hrow' i]
    simp only [heq]
    rw [Finset.sum_filter]
    calc
      (∑ i, if c ∈ A i then p * b i else 0) =
          p * (∑ i, if c ∈ A i then b i else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        split_ifs <;> simp
      _ ≤ p * 1 := mul_le_mul_of_nonneg_left ha hp.le
      _ = p := mul_one p

end MathlibExt.GameTheory.SocialChoice.ApprovalCommittee

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Economics.Externalities.QuotaEquilibrium
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Topology.Order.DenselyOrdered

/-!
# Tests for quota production economies

Example 1 of Anderson and Duanmu has three commodities: carbon dioxide, the regulated one, then
coal and electricity. A private firm turns $r \ge 0$ units of coal into $r$ units of electricity
and emits $r$ units of carbon dioxide; agent 0 owns one unit of coal and consumes electricity,
agent 1 consumes coal, and both lose the square of the total net emissions. When the government
firm holds the whole quota $1/2$, the consumption $(0, 0, 1/2)$ and $(0, 1/2, 0)$, the private
plan $(1/2, -1/2, 1/2)$ and the prices $(-1/4, 1/4, 1/2)$ form a quota equilibrium, in which net
emissions are the quota $1/2$; the economy is a global quota economy, not a cap-and-trade one. In
the associated unregulated economy, the consumption $(0, 0, 1)$ and $0$, the private plan
$(1, -1, 1)$ and the prices $(0, 1/2, 1/2)$ form an equilibrium, with net emissions $1$.

Closed convergence rules out a strict preference that vanishes in the limit: the strict order of
the first coordinate on $[0, 1]$, present for every $t > 0$ and absent at $t = 0$, does not
converge to the empty relation as $t$ decreases to $0$.
-/

namespace Domains.Economics.Externalities.QuotaEquilibrium.Tests

open Domains.Economics.Externalities.QuotaEquilibrium QuotaProductionEconomy
open Filter Topology Matrix

/-! ## Example 1 of the source -/

/-- The consumption set of both agents: no carbon dioxide, nonnegative coal and electricity. -/
private def C : Set (Fin 3 → ℝ) := {x | x 0 = 0 ∧ 0 ≤ x 1 ∧ 0 ≤ x 2}

/-- The government firm produces nothing; the private firm turns `r ≥ 0` units of coal into `r`
units of electricity and emits `r` units of carbon dioxide. -/
private def Y : Fin 2 → Set (Fin 3 → ℝ) := ![{0}, {z | ∃ r : ℝ, 0 ≤ r ∧ z = ![r, -r, r]}]

/-- Agent 0 owns one unit of coal; agent 1 owns nothing. -/
private def endow : Fin 2 → Fin 3 → ℝ := ![![0, 1, 0], 0]

/-- The commodity each agent consumes: electricity for agent 0, coal for agent 1. -/
private def good : Fin 2 → Fin 3 := ![2, 1]

/-- Total net emissions of carbon dioxide. -/
private def netCO2 (x y : Fin 2 → Fin 3 → ℝ) : ℝ :=
  ∑ j, y j 0 + ∑ ω, endow ω 0 - ∑ ω, x ω 0

/-- Agent `ω`'s utility: her consumption of her good minus the squared net emissions. -/
private def utility (ω : Fin 2) (x y : Fin 2 → Fin 3 → ℝ) : ℝ :=
  x ω (good ω) - netCO2 x y ^ 2

/-- The set `A × Y × Δ` of the economy. -/
private def M : Set ((Fin 2 → Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :=
  Set.univ.pi (fun _ : Fin 2 => C) ×ˢ Set.univ.pi Y ×ˢ priceSet 3

/-- Global preferences compare utilities on `A × Y × Δ`. -/
private def globalPref (ω : Fin 2) (s t : (Fin 2 → Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    Prop :=
  s ∈ M ∧ t ∈ M ∧ utility ω t.1 t.2.1 < utility ω s.1 s.2.1

/-- The own-consumption preference of agent `ω`: more of her good is better. -/
private def rel (ω : Fin 2) (a b : Fin 3 → ℝ) : Prop :=
  a ∈ C ∧ b ∈ C ∧ b (good ω) < a (good ω)

private theorem isClosed_C : IsClosed C :=
  (isClosed_eq (continuous_apply 0) continuous_const).inter
    ((isClosed_le continuous_const (continuous_apply 1)).inter
      (isClosed_le continuous_const (continuous_apply 2)))

private theorem convex_C : Convex ℝ C := by
  rintro a ⟨ha0, ha1, ha2⟩ b ⟨hb0, hb1, hb2⟩ s t hs ht -
  refine ⟨?_, ?_, ?_⟩ <;> simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  · rw [ha0, hb0]
    ring
  · positivity
  · positivity

private theorem C_subset_nonneg : C ⊆ {x | 0 ≤ x} := by
  rintro x ⟨h0, h1, h2⟩ i
  fin_cases i
  · exact h0.ge
  · exact h1
  · exact h2

private theorem isOwnConsumptionPreference_rel (ω : Fin 2) :
    IsOwnConsumptionPreference C (rel ω) where
  subset_nonneg := C_subset_nonneg
  isClosed := isClosed_C
  convex := convex_C
  mem_of_prefers := fun _ _ h => ⟨h.1, h.2.1⟩
  continuous := by
    intro x hx y hy hxy
    refine ⟨{a | (x (good ω) + y (good ω)) / 2 < a (good ω)},
      {b | b (good ω) < (x (good ω) + y (good ω)) / 2},
      isOpen_lt continuous_const (continuous_apply _),
      isOpen_lt (continuous_apply _) continuous_const, ?_, ?_, ?_⟩
    · change _ < _
      linarith [hxy.2.2]
    · change _ < _
      linarith [hxy.2.2]
    · rintro a ⟨ha, haC⟩ b ⟨hb, hbC⟩
      exact ⟨haC, hbC, lt_trans hb ha⟩
  irrefl := fun _ h => lt_irrefl _ h.2.2
  acyclic := fun _ _ h h' => lt_asymm h.2.2 h'.2.2

private theorem insert_mem {ω : Fin 2} {x : {i // i ≠ ω} → Fin 3 → ℝ}
    (hx : x ∈ Set.univ.pi fun _ : {i // i ≠ ω} => C) {a : Fin 3 → ℝ} (ha : a ∈ C) :
    (Equiv.funSplitAt ω (Fin 3 → ℝ)).symm (a, x) ∈ Set.univ.pi fun _ : Fin 2 => C := by
  intro i _
  by_cases h : i = ω
  · subst h
    simpa [Equiv.funSplitAt_symm_apply] using ha
  · simpa [Equiv.funSplitAt_symm_apply, h] using hx ⟨i, h⟩ (Set.mem_univ _)

private theorem netCO2_of_mem {x : Fin 2 → Fin 3 → ℝ} (hx : x ∈ Set.univ.pi fun _ : Fin 2 => C)
    (y : Fin 2 → Fin 3 → ℝ) : netCO2 x y = ∑ j, y j 0 + ∑ ω, endow ω 0 := by
  have h : ∀ ω, x ω 0 = 0 := fun ω => (hx ω (Set.mem_univ _)).1
  simp [netCO2, h]

-- On its domain, agent `ω`'s preference map is the constant `rel ω`: the emissions term is the
-- same on both sides of a comparison.
private theorem prefMap_eq {ω : Fin 2}
    {d : ({i // i ≠ ω} → Fin 3 → ℝ) × (Fin 2 → Fin 3 → ℝ) × (Fin 3 → ℝ)}
    (hd : d ∈ Set.univ.pi (fun _ : {i // i ≠ ω} => C) ×ˢ Set.univ.pi Y ×ˢ priceSet 3) :
    prefMap (fun _ => C) globalPref ω d.1 d.2.1 d.2.2 = rel ω := by
  obtain ⟨hx, hy, hp⟩ := hd
  funext a b
  apply propext
  constructor
  · rintro ⟨ha, hb, -, -, hlt⟩
    refine ⟨ha, hb, ?_⟩
    simp only [utility, netCO2_of_mem (insert_mem hx ha), netCO2_of_mem (insert_mem hx hb),
      Equiv.funSplitAt_symm_apply] at hlt
    simpa using hlt
  · rintro ⟨ha, hb, hlt⟩
    refine ⟨ha, hb, ⟨insert_mem hx ha, hy, hp⟩, ⟨insert_mem hx hb, hy, hp⟩, ?_⟩
    simp only [utility, netCO2_of_mem (insert_mem hx ha), netCO2_of_mem (insert_mem hx hb),
      Equiv.funSplitAt_symm_apply]
    simpa using hlt

-- The own-consumption preferences of the example are convex.
example (ω : Fin 2) : IsConvexPreference C (rel ω) := by
  intro x hx
  rintro a ⟨haC, -, -, ha⟩ b ⟨hbC, -, -, hb⟩ s t hs ht hst
  refine ⟨convex_C haC hbC hs ht hst, convex_C haC hbC hs ht hst, hx, ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hx' : s * x (good ω) + t * x (good ω) = x (good ω) := by rw [← add_mul, hst, one_mul]
  rcases hs.lt_or_eq with hs' | rfl
  · nlinarith [mul_pos hs' (sub_pos.2 ha), mul_nonneg ht (sub_pos.2 hb).le]
  · rw [zero_add] at hst
    subst hst
    linarith

/-- Example 1 with the government firm holding the whole quota `1/2` of carbon dioxide. -/
private noncomputable def E : QuotaProductionEconomy 3 1 (Fin 2) (Fin 2) where
  regulated_le := by norm_num
  consumptionSet := fun _ => C
  consumptionSet_nonempty := fun _ => ⟨0, by simp [C]⟩
  isClosed_consumptionSet := fun _ => isClosed_C
  convex_consumptionSet := fun _ => convex_C
  consumptionSet_subset_nonneg := fun _ => C_subset_nonneg
  gov := 0
  productionSet := Y
  productionSet_gov := rfl
  productionSet_nonempty := fun j _ => by
    refine ⟨0, ?_⟩
    fin_cases j
    · simp [Y]
    · exact ⟨0, le_rfl, by ext i; fin_cases i <;> simp⟩
  globalPref := globalPref
  globalPref_mem := fun _ _ _ h => ⟨h.1, h.2.1⟩
  isOwnConsumptionPreference_prefMap := fun ω d hd => by
    rw [prefMap_eq hd]
    exact isOwnConsumptionPreference_rel ω
  tendstoClosed_prefMap := fun ω d hd => by
    rw [prefMap_eq hd]
    refine (tendstoClosed_const _
      (isOwnConsumptionPreference_rel ω).isClosed_nonPreferred).congr ?_
    filter_upwards [self_mem_nhdsWithin] with d' hd'
    exact ⟨rfl, (prefMap_eq hd').symm⟩
  share := ![![0, 1 / 2], ![1, 1 / 2]]
  share_nonneg := by
    intro ω j
    fin_cases ω <;> fin_cases j <;> norm_num
  sum_share := by
    intro j
    fin_cases j <;> norm_num [Fin.sum_univ_two]
  endowment := endow
  endowment_nonneg := by
    intro ω i
    fin_cases ω <;> fin_cases i <;> simp [endow]
  quota := ![![-1 / 2], 0]
  quota_nonpos := by
    intro j i
    fin_cases j <;> fin_cases i <;> norm_num
  disposable := ∅
  le_of_mem_disposable := fun _ h => h.elim

-- The demand sets of the example: a bundle of the budget set with no better bundle in it.
private theorem mem_demand_iff {ω : Fin 2} {x : Fin 2 → Fin 3 → ℝ} {y : Fin 2 → Fin 3 → ℝ}
    {p : Fin 3 → ℝ} (hx : x ∈ Set.univ.pi fun _ : Fin 2 => C) (hy : y ∈ Set.univ.pi Y)
    (hp : p ∈ priceSet 3) (z : Fin 3 → ℝ) :
    z ∈ E.demand ω x y p ↔ z ∈ E.budget ω y p ∧
      ∀ v ∈ C, z ∈ C → z (good ω) < v (good ω) → v ∉ E.budget ω y p := by
  have hd : ((fun i : {i // i ≠ ω} => x i), y, p) ∈
      Set.univ.pi (fun _ : {i // i ≠ ω} => C) ×ˢ Set.univ.pi Y ×ˢ priceSet 3 :=
    ⟨fun i _ => hx i (Set.mem_univ _), hy, hp⟩
  have h := prefMap_eq hd
  change z ∈ {z | z ∈ E.budget ω y p ∧
    ∀ v, prefMap (fun _ => C) globalPref ω (fun i => x i) y p v z → v ∉ E.budget ω y p} ↔ _
  simp only [h, rel, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hz, hv⟩
    exact ⟨hz, fun v hvC hzC hlt => hv v ⟨hvC, hzC, hlt⟩⟩
  · rintro ⟨hz, hv⟩
    exact ⟨hz, fun v ⟨hvC, hzC, hlt⟩ => hv v hvC hzC hlt⟩

/-- The consumption of the quota equilibrium. -/
private noncomputable def xbar : Fin 2 → Fin 3 → ℝ := ![![0, 0, 1 / 2], ![0, 1 / 2, 0]]

/-- The production of the quota equilibrium. -/
private noncomputable def ybar : Fin 2 → Fin 3 → ℝ := ![0, ![1 / 2, -1 / 2, 1 / 2]]

/-- The prices of the quota equilibrium. -/
private noncomputable def pbar : Fin 3 → ℝ := ![-1 / 4, 1 / 4, 1 / 2]

private theorem isQuotaEquilibrium_E : E.IsQuotaEquilibrium xbar ybar pbar := by
  have hx : xbar ∈ Set.univ.pi fun _ : Fin 2 => C := by
    intro ω _
    fin_cases ω <;> norm_num [xbar, C]
  have hy : ybar ∈ Set.univ.pi Y := by
    intro j _
    fin_cases j
    · simp [ybar, Y]
    · exact ⟨1 / 2, by norm_num, by ext i; fin_cases i <;> norm_num [ybar]⟩
  have hp : pbar ∈ priceSet 3 := by
    norm_num [priceSet, pbar, Fin.sum_univ_three, abs_of_neg]
  refine ⟨hx, hy, hp, fun ω => ?_, fun j => ?_, ?_⟩
  · rw [mem_demand_iff hx hy hp]
    fin_cases ω
    · refine ⟨?_, ?_⟩
      · norm_num [budget, MathlibExt.Economics.Consumer.budgetSet, profit, E, xbar, ybar, pbar,
          endow, C, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.take]
      · rintro v ⟨hv0, hv1, hv2⟩ - hlt ⟨-, hv⟩
        norm_num [profit, E, xbar, ybar, pbar, endow, good, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.take, hv0] at hlt hv
        linarith
    · refine ⟨?_, ?_⟩
      · norm_num [budget, MathlibExt.Economics.Consumer.budgetSet, profit, E, xbar, ybar, pbar,
          endow, C, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, Fin.take]
      · rintro v ⟨hv0, hv1, hv2⟩ - hlt ⟨-, hv⟩
        norm_num [profit, E, xbar, ybar, pbar, endow, good, dotProduct, Fin.sum_univ_three,
          Fin.sum_univ_two, Fin.take, hv0] at hlt hv
        linarith
  · rw [mem_supply]
    refine ⟨hy j (Set.mem_univ _), fun w hw => ?_⟩
    fin_cases j
    · simp [E, Y] at hw
      simp [hw, ybar]
    · obtain ⟨r, -, rfl⟩ := hw
      norm_num [ybar, pbar, dotProduct, Fin.sum_univ_three]
      linarith
  · refine ⟨?_, fun n hn => ?_⟩
    · ext i
      fin_cases i
      norm_num [E, xbar, ybar, endow, Fin.sum_univ_two, Fin.take]
    · refine ⟨fun h => h.elim, fun _ => ?_⟩
      fin_cases n
      · simp at hn
      · norm_num [E, xbar, ybar, endow, Fin.sum_univ_two]
      · norm_num [E, xbar, ybar, endow, Fin.sum_univ_two]

-- Net emissions of carbon dioxide equal the government firm's quota `1/2`.
example :
    Fin.take 1 E.regulated_le (∑ j, ybar j + ∑ ω, E.endowment ω - ∑ ω, xbar ω) = ![1 / 2] := by
  rw [isQuotaEquilibrium_E.take_netEmissions]
  ext i
  fin_cases i
  norm_num [E, Fin.sum_univ_two]

-- The extension $E(m)$ of the total quota offset $m = -1/2$ by zeros.
example : Function.extend (Fin.castLE E.regulated_le) (![-1 / 2] : Fin 1 → ℝ) 0 =
    ![-1 / 2, 0, 0] := by
  ext i
  fin_cases i
  · simpa using (Fin.castLE_injective E.regulated_le).extend_apply (![-1 / 2] : Fin 1 → ℝ) 0 0
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; simp at ha)]
    simp
  · rw [Function.extend_apply' _ _ _ (by rintro ⟨a, ha⟩; fin_cases a; simp [Fin.ext_iff] at ha)]
    simp

-- The private firm holds no quota: a global quota economy, not a cap-and-trade one.
example : E.IsGlobalQuota ∧ ¬ E.IsCapAndTrade := by
  refine ⟨fun j hj => ?_, fun h => ?_⟩
  · fin_cases j
    · exact absurd rfl hj
    · rfl
  · have := congrFun h 0
    norm_num [E] at this

-- In the associated unregulated economy, the emitted carbon dioxide may be freely disposed, and
-- the private firm produces at scale `1`.
example :
    E.unregulated.IsQuotaEquilibrium ![![0, 0, 1], 0] ![0, ![1, -1, 1]] ![0, 1 / 2, 1 / 2] := by
  have hx : (![![0, 0, 1], 0] : Fin 2 → Fin 3 → ℝ) ∈ Set.univ.pi fun _ : Fin 2 => C := by
    intro ω _
    fin_cases ω <;> norm_num [C]
  have hy : (![0, ![1, -1, 1]] : Fin 2 → Fin 3 → ℝ) ∈ Set.univ.pi Y := by
    intro j _
    fin_cases j
    · simp [Y]
    · exact ⟨1, by norm_num, by ext i; fin_cases i <;> norm_num⟩
  have hp : (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ) ∈ priceSet 3 := by
    norm_num [priceSet, Fin.sum_univ_three]
  rw [isQuotaEquilibrium_unregulated_iff]
  refine ⟨hx, hy, hp, fun ω => ?_, fun j => ?_, ?_⟩
  · have hd : ((fun i : {i // i ≠ ω} => (![![0, 0, 1], 0] : Fin 2 → Fin 3 → ℝ) i),
        (![0, ![1, -1, 1]] : Fin 2 → Fin 3 → ℝ), (![0, 1 / 2, 1 / 2] : Fin 3 → ℝ)) ∈
        Set.univ.pi (fun _ : {i // i ≠ ω} => C) ×ˢ Set.univ.pi Y ×ˢ priceSet 3 :=
      ⟨fun i _ => hx i (Set.mem_univ _), hy, hp⟩
    rw [show E.consumptionSet = (fun _ => C) from rfl, show E.globalPref = globalPref from rfl,
      prefMap_eq hd]
    fin_cases ω
    · refine ⟨?_, ?_⟩
      · norm_num [MathlibExt.Economics.Consumer.budgetSet, E, endow, C, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_two]
      · rintro v ⟨⟨hv0, hv1, hv2⟩, -, hlt⟩ ⟨-, hv⟩
        norm_num [E, endow, good, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hv0] at hlt hv
        linarith
    · refine ⟨?_, ?_⟩
      · norm_num [MathlibExt.Economics.Consumer.budgetSet, E, endow, C, dotProduct,
          Fin.sum_univ_three, Fin.sum_univ_two]
      · rintro v ⟨⟨hv0, hv1, hv2⟩, -, hlt⟩ ⟨-, hv⟩
        norm_num [E, endow, good, dotProduct, Fin.sum_univ_three, Fin.sum_univ_two, hv0] at hlt hv
        linarith
  · rw [mem_supply]
    refine ⟨hy j (Set.mem_univ _), fun w hw => ?_⟩
    fin_cases j
    · simp [E, Y] at hw
      simp [hw]
    · obtain ⟨r, -, rfl⟩ := hw
      norm_num [dotProduct, Fin.sum_univ_three]
  · refine ⟨fun n hn => ?_, fun n hn => ⟨fun h => h.elim, fun _ => ?_⟩⟩
    · fin_cases n
      · norm_num [E, endow, Fin.sum_univ_two]
      · simp at hn
      · simp at hn
    · fin_cases n
      · simp at hn
      · norm_num [E, endow, Fin.sum_univ_two]
      · norm_num [E, endow, Fin.sum_univ_two]

/-! ## Closed convergence -/

/-- The strict order of the first coordinate on `[0, 1]`, present for `t > 0` only. -/
private def vanishing (t : ℝ) (a b : Fin 1 → ℝ) : Prop :=
  (0 ≤ a 0 ∧ a 0 ≤ 1) ∧ (0 ≤ b 0 ∧ b 0 ≤ 1) ∧ 0 < t ∧ b 0 < a 0

example : ¬ TendstoClosed (fun _ => {a : Fin 1 → ℝ | 0 ≤ a 0 ∧ a 0 ≤ 1}) vanishing (𝓝[≥] 0)
    {a | 0 ≤ a 0 ∧ a 0 ≤ 1} (vanishing 0) := by
  intro h
  have hU : {w : (Fin 1 → ℝ) × (Fin 1 → ℝ) | 1 / 2 < w.1 0 ∧ w.2 0 < 1 / 2} ∈
      𝓝 ((![1], ![0]) : (Fin 1 → ℝ) × (Fin 1 → ℝ)) :=
    ((isOpen_lt continuous_const ((continuous_apply 0).comp continuous_fst)).inter
      (isOpen_lt ((continuous_apply 0).comp continuous_snd) continuous_const)).mem_nhds
      (by norm_num)
  have hev := h.1 (![1], ![0]) (by norm_num) (by norm_num) (fun h => lt_irrefl _ h.2.2.1) _ hU
  have hgt : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
  obtain ⟨t, ⟨w, ⟨hw1, hw2⟩, ha, hb, hn⟩, ht⟩ :=
    ((hev.filter_mono (nhdsWithin_mono _ Set.Ioi_subset_Ici_self)).and hgt).exists
  exact hn ⟨ha, hb, ht, by linarith⟩

end Domains.Economics.Externalities.QuotaEquilibrium.Tests

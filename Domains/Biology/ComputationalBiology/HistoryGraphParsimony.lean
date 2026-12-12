/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Multiset
public import Mathlib.Data.Multiset.Basic

@[expose] public section

/-!
# Cost functions and bound invariants for history graphs

Paten, Zerbino, Hickey and Haussler (2014) measure a history graph `G` of genome evolution by the
minimum, over its realisations (fully specified simple histories), of a cost function `c(s, r)` of
the substitution count `s` and rearrangement count `r`. A cost function is monotone and charges
positive cost to each extra substitution and each extra rearrangement. Their Theorem 1 bounds the
parsimony cost `C(G, c)` between `c` evaluated at two pairs of integer invariants of `G`, and the
bounds coincide when `G` is an ancestral variation graph (AVG).

This module formalizes the cost-function framework and the integer arithmetic the bounds rest on:

* `CostFunction`: a map `ℕ → ℕ → ℝ` strictly increasing in each argument.
* `CostFunction.mono`: monotonicity in both arguments together, the property the source's bound
  argument uses.
* `costBounds_consistent` and `avg_cost_pinned`: the lower bound never exceeds the upper bound, and
  when the two coincide any sandwiched value equals them, the mechanism by which an AVG pins the
  parsimony cost.
* `moduleRepairCost`: the module lower-bound rearrangement count `r_l(G) = ∑_M (⌈|V_M|/2⌉ − 1)`,
  with its additivity and the per-module facts.

The graph-theoretic invariants `s_l, s_u, r_l, r_u` of a history graph and the parsimony cost
`C(G, c)` itself are defined over the thread and history graph structures of the source. Those
structures, and with them Theorem 1 (the bounds), the NP-hardness of `C(G, c)` (Lemma 4) and the
finite-search-space results (Theorems 2–4), need a development of history graphs that this module
does not contain; they are left as follow-up work and are not stated here.

## References

* B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, "A unifying model of genome evolution under
  parsimony", BMC Bioinformatics 15 (2014) 206, Lemmas 1, 4, 5, Theorems 1–4 and Methods.
-/

namespace Domains.Biology.ComputationalBiology.HistoryGraphParsimony

/-- A **cost function** assigns a real cost to a realisation with `s` substitutions and `r`
rearrangements. It is strictly increasing in each argument: one more substitution or one more
rearrangement costs strictly more. This is the source's monotone cost function with positive
substitution and rearrangement costs.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, "A unifying model of genome evolution
under parsimony", BMC Bioinformatics 15 (2014) 206, Methods ("Costing histories"). -/
structure CostFunction where
  /-- The cost of a realisation with `s` substitutions and `r` rearrangements. -/
  cost : ℕ → ℕ → ℝ
  /-- Each additional substitution costs strictly more. -/
  cost_lt_substitution : ∀ s r, cost s r < cost (s + 1) r
  /-- Each additional rearrangement costs strictly more. -/
  cost_lt_rearrangement : ∀ s r, cost s r < cost s (r + 1)

namespace CostFunction

/-- The cost is monotone in the substitution count. -/
theorem mono_substitution (c : CostFunction) (r : ℕ) {s₁ s₂ : ℕ} (h : s₁ ≤ s₂) :
    c.cost s₁ r ≤ c.cost s₂ r := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c.cost_lt_substitution _ _).le

/-- The cost is monotone in the rearrangement count. -/
theorem mono_rearrangement (c : CostFunction) (s : ℕ) {r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    c.cost s r₁ ≤ c.cost s r₂ := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (c.cost_lt_rearrangement _ _).le

/-- **Monotonicity of a cost function.** If `s₁ ≤ s₂` and `r₁ ≤ r₂`, then
`c.cost s₁ r₁ ≤ c.cost s₂ r₂`. This is the property the source invokes to turn its per-count bounds
into a bound on the cost.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Methods ("Costing histories") and the proof of Theorem 1. -/
theorem mono (c : CostFunction) {s₁ s₂ r₁ r₂ : ℕ} (hs : s₁ ≤ s₂) (hr : r₁ ≤ r₂) :
    c.cost s₁ r₁ ≤ c.cost s₂ r₂ :=
  (c.mono_substitution r₁ hs).trans (c.mono_rearrangement s₂ hr)

end CostFunction

/-- **The parsimony bounds are consistent.** For a cost function `c`, if the lower-bound counts are
at most the upper-bound counts (as holds for a history graph, where `s_l ≤ s_u` and `r_l ≤ r_u`),
the lower bound `c(s_l, r_l)` does not exceed the upper bound `c(s_u, r_u)`.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1. -/
theorem costBounds_consistent (c : CostFunction) {sl su rl ru : ℕ} (hs : sl ≤ su) (hr : rl ≤ ru) :
    c.cost sl rl ≤ c.cost su ru :=
  c.mono hs hr

/-- **An AVG pins the parsimony cost.** When the lower and upper bound counts coincide, as they do
for an ancestral variation graph where `s_l = s_u` and `r_l = r_u`, any value `C` sandwiched between
the two bounds equals them. With Theorem 1's sandwich this gives `C(G, c) = c(s_l, r_l)` for an AVG
`G`.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 ("with equality throughout when `G` is an AVG"). -/
theorem avg_cost_pinned (c : CostFunction) {sl su rl ru : ℕ} (hs : sl = su) (hr : rl = ru)
    {C : ℝ} (hlo : c.cost sl rl ≤ C) (hhi : C ≤ c.cost su ru) : C = c.cost sl rl := by
  have h : c.cost su ru = c.cost sl rl := by rw [hs, hr]
  exact le_antisymm (h ▸ hhi) hlo

/-- The number of DCJ rearrangements needed to re-pair a module with `v` sides, `⌈v/2⌉ − 1`. Each
DCJ resolves at most two sides, so a connected module of `v` sides that must be re-paired needs at
least `⌈v/2⌉ − 1` operations. (`⌈v/2⌉` is `(v + 1) / 2` in `ℕ`.)

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 and Methods (the module lower bound `r_l`). -/
def moduleRepair (v : ℕ) : ℕ := (v + 1) / 2 - 1

/-- The module lower-bound rearrangement count `r_l(G) = ∑_M (⌈|V_M|/2⌉ − 1)`, summed over the
module sizes of the module graph.

Source: B. Paten, D. R. Zerbino, G. Hickey and D. Haussler, BMC Bioinformatics 15 (2014) 206,
Theorem 1 and Methods. -/
def moduleRepairCost (sizes : Multiset ℕ) : ℕ := (sizes.map moduleRepair).sum

@[simp] theorem moduleRepairCost_zero : moduleRepairCost 0 = 0 := rfl

/-- The module lower bound is additive over a disjoint union of module graphs. -/
theorem moduleRepairCost_add (s t : Multiset ℕ) :
    moduleRepairCost (s + t) = moduleRepairCost s + moduleRepairCost t := by
  simp only [moduleRepairCost, Multiset.map_add]
  exact Multiset.sum_add _ _

/-- A module contributes no rearrangement exactly when it has at most two sides: its sides are
already matched. -/
theorem moduleRepair_eq_zero_iff {v : ℕ} : moduleRepair v = 0 ↔ v ≤ 2 := by
  unfold moduleRepair; omega

/-- A module's count never exceeds `v − 1`, the cost of resolving it one side at a time. -/
theorem moduleRepair_le (v : ℕ) : moduleRepair v ≤ v - 1 := by
  unfold moduleRepair; omega

/-- Hence the module lower bound is at most `∑_M (|V_M| − 1)`. -/
theorem moduleRepairCost_le (sizes : Multiset ℕ) :
    moduleRepairCost sizes ≤ (sizes.map fun v => v - 1).sum := by
  induction sizes using Multiset.induction with
  | empty => simp [moduleRepairCost]
  | cons a s ih =>
    simp only [moduleRepairCost, Multiset.map_cons, Multiset.sum_cons] at ih ⊢
    exact add_le_add (moduleRepair_le a) ih

end Domains.Biology.ComputationalBiology.HistoryGraphParsimony

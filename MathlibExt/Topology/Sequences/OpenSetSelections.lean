/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.SmallSets

/-!
# Limits of selections from sequences of sets

Shrinking to one point by intersection need not mean eventual containment in every
neighborhood of that point. Conversely, for an increasing open family, a sequence in the
successive set differences cannot have a limit inside the union.
-/

public section

open Set Filter Topology

namespace TopologicalSpace

/-- **Convergence of all selections and eventual containment.**
Let $(U_n)_{n\ge0}$ be nonempty subsets of a topological space $X$ and let $p\in X$.
Every sequence with $x_n\in U_n$ for all $n$ converges to $p$ if and only if, for
each neighborhood $S$ of $p$, one has $U_n\subseteq S$ for all sufficiently large $n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.8, p. 277, https://www.jirka.org/ra/. The exercise asks about decreasing open
sets with singleton intersection; this criterion for arbitrary nonempty sets is derived here. -/
theorem tendsto_all_selections_iff_eventually_subset {X : Type*} [TopologicalSpace X]
    (U : ℕ → Set X) (hne : ∀ n, (U n).Nonempty) (p : X) :
    (∀ x : ℕ → X, (∀ n, x n ∈ U n) → Tendsto x atTop (𝓝 p)) ↔
      ∀ s ∈ 𝓝 p, ∀ᶠ n in atTop, U n ⊆ s := by
  classical
  constructor
  · intro hall s hs
    let x (n : ℕ) := if h : (U n \ s).Nonempty then h.choose else (hne n).choose
    have hx (n : ℕ) : x n ∈ U n := by
      dsimp [x]; split <;> rename_i h
      · exact h.choose_spec.1
      · exact (hne n).choose_spec
    filter_upwards [(hall x hx).eventually hs] with n hn
    by_contra hh
    obtain ⟨a, ha, hna⟩ := not_subset.mp hh
    have hd : (U n \ s).Nonempty := ⟨a, ha, hna⟩
    have hnot : x n ∉ s := by simpa only [x, dite_eq_left hd] using hd.choose_spec.2
    exact hnot hn
  · intro h x hx
    exact (tendsto_smallSets_iff.mpr h).of_smallSets (.of_forall hx)

/-- **A singleton intersection does not force selections to converge to it.**
There is a decreasing sequence of open subsets $U_n$ of the real line, $n\ge0$, with
$\bigcap_n U_n=\{0\}$, and a real sequence with $x_n\in U_n$ for each $n$ that converges
to $1$ and not to $0$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.8, p. 277, https://www.jirka.org/ra/. The real-line counterexample and its
distinct limit are derived here. -/
theorem exists_antitone_open_singleton_inter_selection :
    ∃ U : ℕ → Set ℝ, (∀ n, IsOpen (U n)) ∧ Antitone U ∧ (⋂ n, U n) = {0} ∧
      ∃ x : ℕ → ℝ, (∀ n, x n ∈ U n) ∧ Tendsto x atTop (𝓝 1) ∧ ¬ Tendsto x atTop (𝓝 0) := by
  let δ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hpos (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
  have hm : Antitone δ := by intro i j hij; dsimp [δ]; gcongr
  let U (n : ℕ) := Ioo (-δ n) (δ n) ∪ Ioo 1 (1 + δ n)
  let x (n : ℕ) := 1 + δ n / 2
  have hxo : Tendsto x atTop (𝓝 1) := by simpa [x] using (hδ.div_const 2).const_add 1
  refine ⟨U, fun _ ↦ isOpen_Ioo.union isOpen_Ioo, ?_, ?_, x, ?_, hxo,
    fun hh ↦ one_ne_zero (tendsto_nhds_unique hxo hh)⟩
  · intro i j hij
    exact union_subset_union (Ioo_subset_Ioo (neg_le_neg (hm hij)) (hm hij))
      (Ioo_subset_Ioo le_rfl (add_le_add_right (hm hij) _))
  · ext y; simp only [mem_iInter, mem_singleton_iff]
    constructor
    · intro hy
      by_contra hyz
      obtain ⟨n, hn⟩ := (hδ.eventually_lt_const (abs_pos.mpr hyz)).exists
      have notleft : y ∉ Ioo (-δ n) (δ n) := fun h ↦ hn.not_gt (abs_lt.mpr h)
      have hright : y ∈ Ioo 1 (1 + δ n) := (hy n).resolve_left notleft
      obtain ⟨m, hm'⟩ := (hδ.eventually_lt_const (sub_pos.mpr hright.1)).exists
      have notleft' : y ∉ Ioo (-δ (max n m)) (δ (max n m)) :=
        fun h ↦ notleft (Ioo_subset_Ioo (neg_le_neg (hm (le_max_left _ _)))
          (hm (le_max_left _ _)) h)
      have hright' : y ∈ Ioo 1 (1 + δ (max n m)) := (hy (max n m)).resolve_left notleft'
      linarith [hright'.2, hm (le_max_right n m)]
    · rintro rfl n
      exact Or.inl ⟨by linarith [hpos n], hpos n⟩
  · intro n
    exact Or.inr ⟨by dsimp [x]; linarith [hpos n], by dsimp [x]; linarith [hpos n]⟩

/-- **Limits of selections from successive differences of increasing open sets.**
Let $(V_n)_{n\ge0}$ be an increasing sequence of open subsets of a topological space.
If $x_n\in V_{n+1}\setminus V_n$ for every $n$ and $x_n\to p$, then $p$ belongs to the
boundary of $\bigcup_n V_n$.

Source: The underlying question is posed as an exercise in Jiří Lebl, *Basic Analysis I*, v6.3,
§7.3, Exercise 7.3.11, p. 278, https://www.jirka.org/ra/. The exercise is for a metric space;
the topological-space version is derived here. -/
theorem mem_frontier_iUnion_of_tendsto_layers {X : Type*} [TopologicalSpace X]
    (V : ℕ → Set X) (hop : ∀ n, IsOpen (V n)) (hm : Monotone V) {x : ℕ → X}
    (hx : ∀ n, x n ∈ V (n + 1) \ V n) {p : X} (hp : Tendsto x atTop (𝓝 p)) :
    p ∈ frontier (⋃ n, V n) := by
  rw [(isOpen_iUnion hop).frontier_eq]
  refine ⟨mem_closure_of_tendsto hp (.of_forall fun n ↦ mem_iUnion.mpr ⟨n + 1, (hx n).1⟩), ?_⟩
  intro hmem
  obtain ⟨m, hpm⟩ := mem_iUnion.mp hmem
  obtain ⟨k, hk, hxk⟩ := frequently_atTop.mp (hp.eventually ((hop m).mem_nhds hpm)).frequently m
  exact (hx k).2 (hm hk hxk)

end TopologicalSpace

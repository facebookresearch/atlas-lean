/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Order.Filter.AtTopBot.Prod
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Filter.Cofinite
import Mathlib.Data.Finset.Lattice.Fold

/-!
# Permutation tests for joint limits of double sequences

A permutation of the natural numbers specifies one entry in each row and column of a double
sequence. Even permutations made up only of transpositions and fixed points suffice to test a
joint limit. No prescribed countable collection of tests suffices for all double sequences.
-/

public section

open Filter Function Set
open scoped Topology

namespace MathlibExt.DoubleSequence

private theorem exists_bad_involution {R : ℕ → ℕ → Prop}
    (h : ∀ N, ∃ a ≥ N, ∃ b ≥ N, R a b) :
    ∃ σ : Equiv.Perm ℕ, Involutive σ ∧ ∀ N, ∃ n ≥ N, R n (σ n) := by
  classical
  choose a ha b hb hR using h
  let cut : ℕ → ℕ := Nat.rec 0 (fun _ l ↦ max (a l) (b l) + 1)
  let u k := a (cut k)
  let v k := b (cut k)
  have succ (k) : cut (k+1) = max (u k) (v k) + 1 := rfl
  have inc : StrictMono cut := strictMono_nat_of_lt_succ fun k ↦ by
    rw [succ]; exact Nat.lt_succ_of_le ((ha (cut k)).trans (le_max_left _ _))
  let P (k n : ℕ) := n = u k ∨ n = v k
  have bounds {k n} (hn : P k n) : cut k ≤ n ∧ n < cut (k+1) := by
    rcases hn with rfl | rfl
    · exact ⟨ha _, succ k ▸ Nat.lt_succ_of_le (le_max_left _ _)⟩
    · exact ⟨hb _, succ k ▸ Nat.lt_succ_of_le (le_max_right _ _)⟩
  have onlyBlock {k l n} (hkn : P k n) (hln : P l n) : k = l := by
    have hk := bounds hkn; have hl := bounds hln
    rcases lt_trichotomy k l with hlt | eq | hgt
    · exact False.elim ((hk.2.trans_le (inc.monotone (Nat.succ_le_of_lt hlt))).not_ge hl.1)
    · exact eq
    · exact False.elim ((hl.2.trans_le (inc.monotone (Nat.succ_le_of_lt hgt))).not_ge hk.1)
  let g (n : ℕ) := if H : ∃ k, P k n then Equiv.swap (u H.choose) (v H.choose) n else n
  have act {k n} (hn : P k n) : g n = Equiv.swap (u k) (v k) n := by
    have H : ∃ k, P k n := ⟨k, hn⟩
    simp only [g, dite_eq_left H, onlyBlock H.choose_spec hn]
  have gu (k) : g (u k) = v k := (act (k := k) (Or.inl rfl)).trans (Equiv.swap_apply_left _ _)
  have gv (k) : g (v k) = u k := (act (k := k) (Or.inr rfl)).trans (Equiv.swap_apply_right _ _)
  have hg : Involutive g := by
    intro n
    by_cases H : ∃ k, P k n
    · obtain ⟨k, rfl | rfl⟩ := H
      · rw [gu, gv]
      · rw [gv, gu]
    · have fixed : g n = n := by simp only [g, dite_eq_right H]
      rw [fixed, fixed]
  refine ⟨hg.toPerm g, hg, fun N ↦ ⟨u N, (inc.id_le N).trans (ha (cut N)), ?_⟩⟩
  change R (u N) (g (u N)); rw [gu]; exact hR (cut N)

/-- **A double sequence has a joint limit iff it has that limit along every involution graph.**
For a double sequence $u$ in any topological space and a proposed limit $L$, joint convergence
as both natural indices tend independently to infinity is equivalent to convergence of
$u(n,\sigma(n))$ to $L$ for every permutation of the natural numbers that is its own inverse.
No row or column limits are assumed.

Source: proved here. For related questions on joint and iterated limits, see Jiří Lebl,
*Basic Analysis I*, v6.3, §6.2, Exercises 6.2.13–6.2.14, p. 244, https://www.jirka.org/ra/.
The test by involutions is separate from the comparison of iterated limits. -/
theorem tendsto_joint_iff_involutive_diagonals {X : Type*} [TopologicalSpace X]
    (u : ℕ × ℕ → X) (L : X) : Tendsto u (atTop ×ˢ atTop) (𝓝 L) ↔
      ∀ σ : Equiv.Perm ℕ, Involutive σ → Tendsto (fun n ↦ u (n, σ n)) atTop (𝓝 L) := by
  constructor
  · intro h σ _
    have ht : Tendsto σ atTop atTop := Nat.cofinite_eq_atTop ▸ σ.injective.tendsto_cofinite
    exact h.comp (tendsto_id.prodMk ht)
  · intro h
    rw [prod_atTop_atTop_eq, tendsto_iff_forall_eventually_mem]
    intro U hU
    rw [eventually_atTop_prod_self]
    by_contra! bad
    have H (N) : ∃ i ≥ N, ∃ j ≥ N, u (i, j) ∉ U := by
      obtain ⟨i, j, hi, hj, hu⟩ := bad N
      exact ⟨i, hi, j, hj, hu⟩
    obtain ⟨σ, hσ, hbad⟩ := exists_bad_involution H
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((h σ hσ) hU)
    obtain ⟨n, hn, hnu⟩ := hbad N
    exact hnu (hN n hn)

/-- **No countable family of graph tests detects every failure of a joint limit.**
Given any sequence of functions $p_k:\mathbb N\to\mathbb N$, there is a double sequence of
zeros and ones whose rows, columns and all graphs $n\mapsto(n,p_k(n))$ are eventually zero,
yet which does not converge jointly to zero. This applies in particular to any countable list
of permutation tests.

Source: proved here. Compare the joint and iterated limit questions in Jiří Lebl,
*Basic Analysis I*, v6.3, §6.2, Exercises 6.2.13–6.2.14, p. 244, https://www.jirka.org/ra/.
The simultaneous avoidance of a prescribed countable family is a different conclusion. -/
theorem exists_zero_one_evading_countably_many_diagonals (p : ℕ → ℕ → ℕ) :
    ∃ u : ℕ × ℕ → ℝ, (∀ q, u q = 0 ∨ u q = 1) ∧
      (∀ i, ∀ᶠ j in atTop, u (i, j) = 0) ∧ (∀ j, ∀ᶠ i in atTop, u (i, j) = 0) ∧
      (∀ k, ∀ᶠ i in atTop, u (i, p k i) = 0) ∧ ¬Tendsto u (atTop ×ˢ atTop) (𝓝 0) := by
  let s (i : ℕ) := i + (Finset.range (i+1)).sup (fun k ↦ p k i) + 1
  let u (q : ℕ × ℕ) : ℝ := if q.2 = s q.1 then 1 else 0
  have hi (i) : i < s i := by dsimp [s]; omega
  have hp {k i} (h : k ≤ i) : p k i < s i := by
    have H := Finset.le_sup (s := Finset.range (i+1)) (f := fun k ↦ p k i)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    dsimp [s]; omega
  refine ⟨u, fun q ↦ by dsimp [u]; split_ifs <;> simp, ?_, ?_, ?_, ?_⟩
  · intro i; filter_upwards [eventually_gt_atTop (s i)] with j hj; simp [u, hj.ne']
  · intro j; filter_upwards [eventually_ge_atTop j] with i hij; simp [u, (hij.trans_lt (hi i)).ne]
  · intro k; filter_upwards [eventually_ge_atTop k] with i hki; simp [u, (hp hki).ne]
  · intro h
    have hs : Tendsto s atTop atTop := tendsto_atTop.mpr fun N ↦
      (eventually_ge_atTop N).mono fun i hNi ↦ hNi.trans (hi i).le
    have H : Tendsto (fun i ↦ u (i, s i)) atTop (𝓝 0) := h.comp (tendsto_id.prodMk hs)
    have h1 : Tendsto (fun i ↦ u (i, s i)) atTop (𝓝 1) := by simp [u]
    exact zero_ne_one (tendsto_nhds_unique H h1)

end MathlibExt.DoubleSequence

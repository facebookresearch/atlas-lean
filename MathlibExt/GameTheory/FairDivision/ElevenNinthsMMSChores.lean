/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.FairDivision.OrderedInstanceReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Eleven-ninths maximin share allocations of chores

Agents form a finite type `ι` and chores a finite type `γ`. Agent `i` has a cost `c i g ≥ 0` for
the chore `g`, and the cost of a bundle to her is the sum of the costs of its chores
(`bundleValue c i`). An allocation `A : γ → ι` gives every chore to an agent. The chores maximin
share `choreMaximinShare c i` of agent `i` is the least, over all allocations, of the largest cost
to her of a bundle.

## Main definitions

* `choreMaximinShare c i`: the chores maximin share.

## Main results

* `choreMaximinShare_eq_neg_maximinShare`: the chores maximin share for the costs `c` is minus the
  maximin share for the values `-c`.
* `exists_bundleValue_le_eleven_ninths_choreMaximinShare`: some allocation gives every agent a
  bundle costing her at most `11/9` times her chores maximin share.

## Implementation notes

The proof follows Huang and Lu. It first passes to the ordered instance, in which all agents rank
the chores alike: `ordered_instance_reduction` for the values `-c` gives it, and its choosing
sequence is their Algorithm 4. The chores of the ordered instance are relabelled by `Fin.rev`, so
that costs do not increase with the index.

On such an instance their Algorithm 1 runs `n = Fintype.card ι` rounds with the thresholds
`11/9` times the maximin shares (`roundState`). Each round builds a bundle by scanning the
remaining chores from the largest (`fillBundle`): a chore is added when some remaining agent
finds the bundle with it within her threshold. Then one such agent takes the bundle and leaves.
The analysis is for the last agent `ω`, with maximin share `μ`, who stays until the last round:

* (Lemma 3) a remaining chore costing her at most `2μ/9` would make every bundle cost her more
  than `μ`, more than all chores together;
* (Lemma 4) her large chores still remaining split into good bundles, one for each remaining
  agent. A good bundle costs her at most `μ`, or has four chores whose largest and smallest cost
  less than `5μ/9` together (`Good`). Each round keeps this (`StepData.step`).

Huang and Lu keep the bundles good by swapping and moving chores (Claims 1 and 2). In the cases
of Claim 1 the proof here instead compares sets of chores by counting: a set `N` is dominated by
`O` when, for every index `t`, `N` has at most as many chores up to `t` as `O` (`Dominated`).
Dominated sets cost no more, and a set of large chores dominated by a good bundle is good. The
chores of the bundle holding the largest remaining chore that the new bundle leaves out are then
split among the bundles that the new bundle took chores from (`Dominated.exists_split`). In the
case of Claim 2 the same two chores move as in their proof.

## Notes

* Huang and Lu remark after their Theorem 1 that running the algorithm with approximate maximin
  shares, computed by a polynomial-time approximation scheme for scheduling, gives an allocation
  within `11/9 + ε` of the maximin shares in polynomial time. Their Example 4.1 shows that
  Algorithm 1 can fail with thresholds below `20/17` times the maximin shares.
* Feige, Sapir and Tauber (Theorem 5) give three agents and nine chores for which every
  allocation gives some agent at least `44/43` times her maximin share. They omit the details of
  the verification. Neither statement is formalized here.

## References

* X. Huang and P. Lu, *An algorithmic framework for approximating maximin share allocation of
  chores*, Proceedings of the 22nd ACM Conference on Economics and Computation (EC '21),
  630–631; arXiv:1907.04505v4 (the version read).
* U. Feige, A. Sapir and L. Tauber, *A tight negative example for MMS fair allocations*,
  Web and Internet Economics (WINE 2021), Lecture Notes in Computer Science, Springer, 2022,
  355–372; numbering of arXiv:2104.04977v2 (the version read).
-/

@[expose] public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

open Finset

/-! ### Domination of sets of chores -/

section Domination

variable {m : ℕ}

-- `N` is dominated by `O` when, for every index `t`, `N` has at most as many elements up to `t`
-- as `O`; with costs nonincreasing in the index, the elements of `N` can then be matched to
-- elements of `O` that cost at least as much.
private def Dominated (N O : Finset (Fin m)) : Prop :=
  ∀ t : Fin m, (N.filter (· ≤ t)).card ≤ (O.filter (· ≤ t)).card

private theorem dominated_of_subset {N O : Finset (Fin m)} (h : N ⊆ O) : Dominated N O :=
  fun _ => card_le_card (filter_subset_filter _ h)

private theorem Dominated.trans {N O Q : Finset (Fin m)} (h₁ : Dominated N O)
    (h₂ : Dominated O Q) : Dominated N Q :=
  fun t => (h₁ t).trans (h₂ t)

private theorem Dominated.union {N₁ N₂ O₁ O₂ : Finset (Fin m)} (h₁ : Dominated N₁ O₁)
    (h₂ : Dominated N₂ O₂) (hN : Disjoint N₁ N₂) (hO : Disjoint O₁ O₂) :
    Dominated (N₁ ∪ N₂) (O₁ ∪ O₂) := fun t => by
  rw [filter_union, filter_union, card_union_of_disjoint (disjoint_filter_filter hN),
    card_union_of_disjoint (disjoint_filter_filter hO)]
  exact Nat.add_le_add (h₁ t) (h₂ t)

private theorem Dominated.insert_le {S S' : Finset (Fin m)} (h : Dominated S S') {x o : Fin m}
    (hx : x ∉ S) (ho : o ∉ S') (hox : o ≤ x) : Dominated (insert x S) (insert o S') := fun t => by
  rw [filter_insert, filter_insert]
  by_cases hxt : x ≤ t
  · have hot : o ≤ t := hox.trans hxt
    simp only [hxt, hot, ↓reduceIte]
    rw [card_insert_of_notMem (fun h' => hx (mem_filter.1 h').1),
      card_insert_of_notMem (fun h' => ho (mem_filter.1 h').1)]
    exact Nat.add_le_add_right (h t) 1
  · simp only [hxt, ↓reduceIte]
    split_ifs
    · exact (h t).trans (card_le_card (subset_insert _ _))
    · exact h t

private theorem Dominated.sdiff {N O : Finset (Fin m)} (h : Dominated N O) :
    Dominated (N \ O) (O \ N) := fun t => by
  have e1 : (N.filter (· ≤ t)).card = ((N \ O).filter (· ≤ t)).card +
      ((N ∩ O).filter (· ≤ t)).card := by
    rw [← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter N O)),
      ← filter_union, sdiff_union_inter]
  have e2 : (O.filter (· ≤ t)).card = ((O \ N).filter (· ≤ t)).card +
      ((N ∩ O).filter (· ≤ t)).card := by
    rw [inter_comm, ← card_union_of_disjoint (disjoint_filter_filter (disjoint_sdiff_inter O N)),
      ← filter_union, sdiff_union_inter]
  have := h t
  omega

private theorem Dominated.card_le {N O : Finset (Fin m)} (h : Dominated N O) :
    N.card ≤ O.card := by
  rcases N.eq_empty_or_nonempty with rfl | hN
  · simp
  · have e : N.filter (· ≤ N.max' hN) = N := by
      ext x
      simp only [mem_filter, and_iff_left_iff_imp]
      exact fun hx => N.le_max' x hx
    calc N.card = (N.filter (· ≤ N.max' hN)).card := by rw [e]
      _ ≤ (O.filter (· ≤ N.max' hN)).card := h _
      _ ≤ O.card := card_filter_le _ _

-- Removing the first element of `N` and the first element of `O` keeps the domination.
private theorem Dominated.erase_min' {N O : Finset (Fin m)} (h : Dominated N O)
    (hN : N.Nonempty) : ∃ hO : O.Nonempty, O.min' hO ≤ N.min' hN ∧
      Dominated (N.erase (N.min' hN)) (O.erase (O.min' hO)) := by
  have h1 : 1 ≤ (O.filter (· ≤ N.min' hN)).card := by
    have : 1 ≤ (N.filter (· ≤ N.min' hN)).card :=
      card_pos.2 ⟨N.min' hN, mem_filter.2 ⟨N.min'_mem hN, le_rfl⟩⟩
    exact this.trans (h _)
  obtain ⟨o, ho⟩ := card_pos.1 h1
  have hO : O.Nonempty := ⟨o, (mem_filter.1 ho).1⟩
  have hon : O.min' hO ≤ N.min' hN := (O.min'_le o (mem_filter.1 ho).1).trans (mem_filter.1 ho).2
  refine ⟨hO, hon, fun t => ?_⟩
  rw [filter_erase, filter_erase]
  by_cases ht : N.min' hN ≤ t
  · have hm1 : N.min' hN ∈ N.filter (· ≤ t) := mem_filter.2 ⟨N.min'_mem hN, ht⟩
    have hm2 : O.min' hO ∈ O.filter (· ≤ t) := mem_filter.2 ⟨O.min'_mem hO, hon.trans ht⟩
    rw [card_erase_of_mem hm1, card_erase_of_mem hm2]
    exact Nat.sub_le_sub_right (h t) 1
  · have : N.filter (· ≤ t) = ∅ := by
      ext x
      simp only [mem_filter, Finset.notMem_empty, iff_false, not_and, not_le]
      exact fun hx => lt_of_lt_of_le (not_le.1 ht) (N.min'_le x hx)
    rw [this]
    simp

-- With costs nonincreasing in the index and nonnegative, a dominated set costs at most as much.
private theorem Dominated.sum_le {w : Fin m → ℝ} (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k) :
    ∀ (n : ℕ) (N O : Finset (Fin m)), N.card = n → Dominated N O →
      ∑ k ∈ N, w k ≤ ∑ k ∈ O, w k := by
  intro n
  induction n with
  | zero =>
    intro N O hn _
    rw [card_eq_zero.1 hn, sum_empty]
    exact sum_nonneg fun k _ => hw0 k
  | succ n ih =>
    intro N O hn h
    have hN : N.Nonempty := card_pos.1 (by omega)
    obtain ⟨hO, hon, h'⟩ := h.erase_min' hN
    have := ih (N.erase (N.min' hN)) (O.erase (O.min' hO))
      (by rw [card_erase_of_mem (N.min'_mem hN)]; omega) h'
    rw [← add_sum_erase N w (N.min'_mem hN), ← add_sum_erase O w (O.min'_mem hO)]
    linarith [hw hon]

-- If `X` is dominated by `Y`, whose elements carry labels, then `X` can be labelled so that the
-- elements of `X` with each label are dominated by those of `Y` with the same label.
private theorem Dominated.exists_split {κ : Type*} [DecidableEq κ] (lab : Fin m → κ) :
    ∀ (n : ℕ) (X Y : Finset (Fin m)), X.card = n → Dominated X Y →
      ∃ lab' : Fin m → κ, ∀ l, Dominated (X.filter (lab' · = l)) (Y.filter (lab · = l)) := by
  classical
  intro n
  induction n with
  | zero =>
    intro X Y hn _
    refine ⟨lab, fun l => ?_⟩
    rw [card_eq_zero.1 hn, filter_empty]
    exact dominated_of_subset (empty_subset _)
  | succ n ih =>
    intro X Y hn h
    have hX : X.Nonempty := card_pos.1 (by omega)
    obtain ⟨hY, hyx, h'⟩ := h.erase_min' hX
    obtain ⟨lab'', hlab''⟩ := ih (X.erase (X.min' hX)) (Y.erase (Y.min' hY))
      (by rw [card_erase_of_mem (X.min'_mem hX)]; omega) h'
    refine ⟨Function.update lab'' (X.min' hX) (lab (Y.min' hY)), fun l => ?_⟩
    have eX : X.filter (Function.update lab'' (X.min' hX) (lab (Y.min' hY)) · = l) =
        if lab (Y.min' hY) = l then insert (X.min' hX) ((X.erase (X.min' hX)).filter (lab'' · = l))
        else (X.erase (X.min' hX)).filter (lab'' · = l) := by
      ext x
      by_cases hx : x = X.min' hX
      · subst hx
        split_ifs with hl <;> simp [hl, X.min'_mem hX]
      · split_ifs with hl <;> simp [hx]
    have eY : Y.filter (lab · = l) =
        if lab (Y.min' hY) = l then insert (Y.min' hY) ((Y.erase (Y.min' hY)).filter (lab · = l))
        else (Y.erase (Y.min' hY)).filter (lab · = l) := by
      ext y
      by_cases hy : y = Y.min' hY
      · subst hy
        split_ifs with hl <;> simp [hl, Y.min'_mem hY]
      · split_ifs with hl <;> simp [hy]
    rw [eX, eY]
    split_ifs with hl
    · exact (hlab'' l).insert_le (by simp) (by simp) hyx
    · exact hlab'' l

-- An element of a dominated set has an element of the dominating set at or before it.
private theorem Dominated.exists_le {N O : Finset (Fin m)} (h : Dominated N O) {x : Fin m}
    (hx : x ∈ N) : ∃ o ∈ O, o ≤ x := by
  have h0 : x ∈ N.filter (· ≤ x) := mem_filter.2 ⟨hx, le_rfl⟩
  have h1 : 0 < (O.filter (· ≤ x)).card := lt_of_lt_of_le (card_pos.2 ⟨x, h0⟩) (h x)
  obtain ⟨o, ho⟩ := card_pos.1 h1
  exact ⟨o, (mem_filter.1 ho).1, (mem_filter.1 ho).2⟩

end Domination

/-! ### Good bundles of large chores -/

section Good

variable {m : ℕ} {w : Fin m → ℝ} {μ : ℝ}

-- A bundle of chores is good, for costs `w` and a maximin share `μ`, if it costs at most `μ`, or
-- has four chores and its largest and its smallest chore cost less than `5μ/9` together.
private def Good (w : Fin m → ℝ) (μ : ℝ) (B : Finset (Fin m)) : Prop :=
  ∑ k ∈ B, w k ≤ μ ∨ (B.card = 4 ∧ ∀ h : B.Nonempty, w (B.min' h) + w (B.max' h) < 5 / 9 * μ)

-- A set of chores each costing more than `2μ/9` costs more than `2μ/9` times its size.
private theorem card_mul_lt_sum {B : Finset (Fin m)} (hB : B.Nonempty)
    (hL : ∀ x ∈ B, 2 / 9 * μ < w x) : (B.card : ℝ) * (2 / 9 * μ) < ∑ k ∈ B, w k := by
  have := sum_lt_sum_of_nonempty hB hL
  simpa [sum_const, nsmul_eq_mul] using this

private theorem Good.card_le {B : Finset (Fin m)} (hμ : 0 < μ) (hL : ∀ x ∈ B, 2 / 9 * μ < w x)
    (hB : Good w μ B) : B.card ≤ 4 := by
  rcases hB with h | ⟨h, -⟩
  · by_contra hc
    push Not at hc
    have hne : B.Nonempty := card_pos.1 (by omega)
    have h1 := card_mul_lt_sum hne hL
    have h5 : (5 : ℝ) ≤ B.card := by exact_mod_cast hc
    nlinarith
  · omega

private theorem Good.le_of_mem {B : Finset (Fin m)} (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k)
    (hμ : 0 < μ) (hL : ∀ x ∈ B, 2 / 9 * μ < w x) (hB : Good w μ B) {x : Fin m} (hx : x ∈ B) :
    w x ≤ μ := by
  rcases hB with h | ⟨-, h⟩
  · exact (single_le_sum (fun k _ => hw0 k) hx).trans h
  · have hne : B.Nonempty := ⟨x, hx⟩
    have h1 := h hne
    have h2 : w x ≤ w (B.min' hne) := hw (B.min'_le x hx)
    have h3 := hL _ (B.max'_mem hne)
    linarith

-- In a good bundle of four large chores, every chore costs less than `μ/3`.
private theorem Good.lt_third {B : Finset (Fin m)} (hw : Antitone w)
    (hL : ∀ x ∈ B, 2 / 9 * μ < w x) (hB : Good w μ B) (h4 : B.card = 4) {x : Fin m}
    (hx : x ∈ B) : w x < 1 / 3 * μ := by
  rcases hB with h | ⟨-, h⟩
  · have hne : (B.erase x).Nonempty := card_pos.1 (by rw [card_erase_of_mem hx]; omega)
    have h1 := card_mul_lt_sum hne fun y hy => hL y (mem_of_mem_erase hy)
    rw [card_erase_of_mem hx, h4] at h1
    rw [← add_sum_erase B w hx] at h
    norm_num at h1
    linarith
  · have hne : B.Nonempty := ⟨x, hx⟩
    have h1 := h hne
    have h2 : w x ≤ w (B.min' hne) := hw (B.min'_le x hx)
    have h3 := hL _ (B.max'_mem hne)
    linarith

-- In a good bundle of four large chores, the largest and the smallest chore cost less than `5μ/9`
-- together.
private theorem Good.min'_add_max' {B : Finset (Fin m)}
    (hL : ∀ x ∈ B, 2 / 9 * μ < w x) (hB : Good w μ B) (h4 : B.card = 4) (hne : B.Nonempty) :
    w (B.min' hne) + w (B.max' hne) < 5 / 9 * μ := by
  rcases hB with h | ⟨-, h⟩
  · have hlt : B.min' hne < B.max' hne := B.min'_lt_max'_of_card (by omega)
    have hmem1 := B.min'_mem hne
    have hmem2 : B.max' hne ∈ B.erase (B.min' hne) := mem_erase.2 ⟨hlt.ne', B.max'_mem hne⟩
    set C := (B.erase (B.min' hne)).erase (B.max' hne) with hC
    have hCne : C.Nonempty := card_pos.1 (by
      rw [hC, card_erase_of_mem hmem2, card_erase_of_mem hmem1]; omega)
    have hCcard : C.card = 2 := by
      rw [hC, card_erase_of_mem hmem2, card_erase_of_mem hmem1]; omega
    have h1 := card_mul_lt_sum hCne fun y hy => hL y (mem_of_mem_erase (mem_of_mem_erase hy))
    rw [hCcard] at h1
    rw [← add_sum_erase B w hmem1, ← add_sum_erase _ w hmem2] at h
    norm_num at h1
    linarith
  · exact h hne

-- Every chore of a good bundle is in a good bundle; more generally, a set of large chores
-- dominated by a good bundle is good.
private theorem Good.of_dominated {N O : Finset (Fin m)} (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k)
    (hLO : ∀ x ∈ O, 2 / 9 * μ < w x) (hO : Good w μ O) (h : Dominated N O) : Good w μ N := by
  have hsum := h.sum_le hw hw0 N.card N O rfl
  rcases hO with hO' | ⟨hO4, hU⟩
  · exact Or.inl (hsum.trans hO')
  have hgood : Good w μ O := Or.inr ⟨hO4, hU⟩
  have hNcard : N.card ≤ 4 := hO4 ▸ h.card_le
  have hthird : ∀ x ∈ N, w x < 1 / 3 * μ := fun x hx => by
    obtain ⟨o, ho, hox⟩ := h.exists_le hx
    exact (hw hox).trans_lt (hgood.lt_third hw hLO hO4 ho)
  have hμ : 0 < μ := by
    obtain ⟨o, ho⟩ := card_pos.1 (by omega : 0 < O.card)
    have h1 := hLO o ho
    have h2 := hgood.lt_third hw hLO hO4 ho
    linarith
  rcases Nat.lt_or_ge N.card 4 with h3 | h4
  · left
    have : ∑ k ∈ N, w k ≤ ∑ _k ∈ N, 1 / 3 * μ := sum_le_sum fun k hk => (hthird k hk).le
    rw [sum_const, nsmul_eq_mul] at this
    have hc : (N.card : ℝ) ≤ 3 := by exact_mod_cast (by omega : N.card ≤ 3)
    nlinarith
  · have hN4 : N.card = 4 := le_antisymm hNcard h4
    refine Or.inr ⟨hN4, fun hne => ?_⟩
    have hOne : O.Nonempty := card_pos.1 (by omega)
    obtain ⟨o, ho, hox⟩ := h.exists_le (N.min'_mem hne)
    have h1 : w (N.min' hne) ≤ w (O.min' hOne) := hw ((O.min'_le o ho).trans hox)
    have hfull : O.filter (· ≤ N.max' hne) = O := by
      apply eq_of_subset_of_card_le (filter_subset _ _)
      have e : N.filter (· ≤ N.max' hne) = N := by
        ext x
        simp only [mem_filter, and_iff_left_iff_imp]
        exact fun hx => N.le_max' x hx
      have := h (N.max' hne)
      rw [e, hN4] at this
      omega
    have h2 : O.max' hOne ≤ N.max' hne := by
      have hm : O.max' hOne ∈ O.filter (· ≤ N.max' hne) := by
        rw [hfull]; exact O.max'_mem hOne
      exact (mem_filter.1 hm).2
    have h3 := hU hOne
    linarith [hw h2]

private theorem Good.of_subset {N O : Finset (Fin m)} (hw : Antitone w) (hw0 : ∀ k, 0 ≤ w k)
    (hLO : ∀ x ∈ O, 2 / 9 * μ < w x) (hO : Good w μ O) (h : N ⊆ O) : Good w μ N :=
  hO.of_dominated hw hw0 hLO (dominated_of_subset h)

end Good

/-! ### The bundles of the algorithm -/

section Fill

variable {m : ℕ}

open scoped Classical in
-- The first `j` steps of building a bundle from the remaining chores `R`: chore `j` is added when
-- it remains and the bundle with it is accepted.
private noncomputable def fillUpTo (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) :
    ℕ → Finset (Fin m)
  | 0 => ∅
  | j + 1 =>
    if h : j < m then
      if (⟨j, h⟩ : Fin m) ∈ R ∧ acc (insert ⟨j, h⟩ (fillUpTo acc R j)) then
        insert ⟨j, h⟩ (fillUpTo acc R j)
      else fillUpTo acc R j
    else fillUpTo acc R j

-- The bundle that Huang and Lu's Algorithm 1 builds from the remaining chores `R`, scanning them
-- by increasing index (so by decreasing cost when costs are nonincreasing in the index): a chore
-- is added when the bundle with it is accepted (`acc`).
private noncomputable def fillBundle (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) :
    Finset (Fin m) :=
  fillUpTo acc R m

private theorem mem_fillUpTo (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) :
    ∀ (j : ℕ) (k : Fin m), k ∈ fillUpTo acc R j ↔ k.val < j ∧ k ∈ fillUpTo acc R (k.val + 1) := by
  intro j
  induction j with
  | zero => intro k; simp [fillUpTo]
  | succ j ih =>
    intro k
    rcases eq_or_ne k.val j with hk | hk
    · constructor
      · intro h; exact ⟨by omega, hk ▸ h⟩
      · intro h; exact hk ▸ h.2
    · have hj : k ∈ fillUpTo acc R (j + 1) ↔ k ∈ fillUpTo acc R j := by
        simp only [fillUpTo]
        split_ifs with h1 h2
        · rw [mem_insert]
          constructor
          · rintro (h | h)
            · exact absurd (congrArg Fin.val h) hk
            · exact h
          · exact Or.inr
        · exact Iff.rfl
        · exact Iff.rfl
      rw [hj, ih k]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩

private theorem fillUpTo_eq_filter (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) (k : Fin m) :
    fillUpTo acc R k.val = (fillBundle acc R).filter (· < k) := by
  ext x
  rw [mem_filter, fillBundle, mem_fillUpTo, mem_fillUpTo acc R m]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨⟨x.isLt, h2⟩, h1⟩
  · rintro ⟨⟨-, h2⟩, h1⟩; exact ⟨h1, h2⟩

-- A chore is in the bundle exactly when it remains and the bundle with it of the chores added
-- before it is accepted.
private theorem mem_fillBundle (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) (k : Fin m) :
    k ∈ fillBundle acc R ↔ k ∈ R ∧ acc (insert k ((fillBundle acc R).filter (· < k))) := by
  classical
  have hk : k ∈ fillBundle acc R ↔ k ∈ fillUpTo acc R (k.val + 1) := by
    rw [fillBundle, mem_fillUpTo acc R m]
    exact ⟨fun h => h.2, fun h => ⟨k.isLt, h⟩⟩
  rw [hk, ← fillUpTo_eq_filter]
  have hnot : k ∉ fillUpTo acc R k.val := fun h => by
    have := ((mem_fillUpTo acc R k.val k).1 h).1
    omega
  simp only [fillUpTo, k.isLt, ↓reduceDIte]
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => mem_insert_self _ _⟩
  · exact ⟨fun h' => absurd h' hnot, fun h' => absurd h' h⟩

private theorem fillBundle_subset (acc : Finset (Fin m) → Prop) (R : Finset (Fin m)) :
    fillBundle acc R ⊆ R := fun k hk => ((mem_fillBundle acc R k).1 hk).1

end Fill

/-! ### One round, from the view of the last agent -/

section Step

variable {m : ℕ} {w : Fin m → ℝ} {μ : ℝ} {R A : Finset (Fin m)}

-- The chores of `R` costing more than `2μ/9`: the large chores, for costs `w` and a maximin share
-- `μ`.
private noncomputable def largePart (w : Fin m → ℝ) (μ : ℝ) (R : Finset (Fin m)) : Finset (Fin m) :=
  R.filter (fun x => 2 / 9 * μ < w x)

private theorem mem_largePart {x : Fin m} :
    x ∈ largePart w μ R ↔ x ∈ R ∧ 2 / 9 * μ < w x := mem_filter

private theorem largePart_sdiff : largePart w μ (R \ A) = largePart w μ R \ A := by
  ext x
  simp only [mem_largePart, mem_sdiff]
  tauto

private theorem sum_insert_le_add {s : Finset (Fin m)} (hw0 : ∀ k, 0 ≤ w k) (a : Fin m) :
    ∑ k ∈ insert a s, w k ≤ w a + ∑ k ∈ s, w k := by
  by_cases ha : a ∈ s
  · rw [insert_eq_of_mem ha]; linarith [hw0 a]
  · rw [sum_insert ha]

-- Two sorted forms of small sets of chores.
private theorem exists_sorted_three {B : Finset (Fin m)} (h : B.card = 3) :
    ∃ a b c, a < b ∧ b < c ∧ B = {a, b, c} := by
  set e := B.orderEmbOfFin h
  refine ⟨e 0, e 1, e 2, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  rw [← B.image_orderEmbOfFin_univ h]
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
  · rintro (rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

private theorem exists_sorted_four {B : Finset (Fin m)} (h : B.card = 4) :
    ∃ a b c d, a < b ∧ b < c ∧ c < d ∧ B = {a, b, c, d} := by
  set e := B.orderEmbOfFin h
  refine ⟨e 0, e 1, e 2, e 3, e.strictMono (by decide), e.strictMono (by decide),
    e.strictMono (by decide), ?_⟩
  rw [← B.image_orderEmbOfFin_univ h]
  ext x
  simp only [mem_image, mem_univ, true_and, mem_insert, mem_singleton]
  constructor
  · rintro ⟨i, rfl⟩; fin_cases i <;> simp [e]
  · rintro (rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩

-- The facts about one bundle `A` built from the remaining chores `R` that the analysis uses, for
-- the costs `w` of the last agent and her maximin share `μ`: every remaining chore left out of
-- `A` would make the chores added before it cost her more than `11μ/9`.
private structure StepData (w : Fin m → ℝ) (μ : ℝ) (R A : Finset (Fin m)) : Prop where
  anti : Antitone w
  nonneg : ∀ k, 0 ≤ w k
  pos : 0 < μ
  sub : A ⊆ R
  rej : ∀ x ∈ R, x ∉ A → 11 / 9 * μ < ∑ k ∈ insert x (A.filter (· < x)), w k

namespace StepData

private theorem accept (D : StepData w μ R A) {x : Fin m} (hx : x ∈ R)
    (h : ∑ k ∈ insert x (A.filter (· < x)), w k ≤ 11 / 9 * μ) : x ∈ A := by
  by_contra hxA
  exact absurd h (not_le.2 (D.rej x hx hxA))

private theorem exists_new (D : StepData w μ R A) {b : Fin m} (hb : b ∈ R) (hbA : b ∉ A)
    {S : Finset (Fin m)} (h : ∑ k ∈ insert b S, w k ≤ 11 / 9 * μ) :
    ∃ a ∈ A, a < b ∧ a ∉ S := by
  by_contra hne
  push Not at hne
  have hsub : insert b (A.filter (· < b)) ⊆ insert b S := insert_subset_insert b fun a ha =>
    hne a (mem_filter.1 ha).1 (mem_filter.1 ha).2
  have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => D.nonneg k
  linarith [D.rej b hb hbA]

private theorem large_of_lt (D : StepData w μ R A) {x y : Fin m} (hx : x ∈ largePart w μ R)
    (hy : y ∈ A) (hyx : y ≤ x) : y ∈ largePart w μ R :=
  mem_largePart.2 ⟨D.sub hy, (mem_largePart.1 hx).2.trans_le (D.anti hyx)⟩

end StepData

-- The sum over a set of at most three named chores is at most the sum of their costs.
private theorem sum_three_le (hw0 : ∀ k, 0 ≤ w k) (a b c : Fin m) :
    ∑ k ∈ ({a, b, c} : Finset (Fin m)), w k ≤ w a + w b + w c := by
  have h1 := sum_insert_le_add (s := {b, c}) hw0 a
  have h2 := sum_insert_le_add (s := {c}) hw0 b
  rw [sum_singleton] at h2
  linarith

private theorem sum_two_le (hw0 : ∀ k, 0 ≤ w k) (a b : Fin m) :
    ∑ k ∈ ({a, b} : Finset (Fin m)), w k ≤ w a + w b := by
  have h1 := sum_insert_le_add (s := {b}) hw0 a
  rw [sum_singleton] at h1
  exact h1

-- The largest remaining large chore goes into the bundle, when it lies in a good bundle of large
-- chores.
private theorem StepData.min'_mem (D : StepData w μ R A) (hL : (largePart w μ R).Nonempty)
    {B : Finset (Fin m)} (hBL : B ⊆ largePart w μ R) (hx1 : (largePart w μ R).min' hL ∈ B)
    (hB : Good w μ B) : (largePart w μ R).min' hL ∈ A := by
  have hLB : ∀ x ∈ B, 2 / 9 * μ < w x := fun x hx => (mem_largePart.1 (hBL hx)).2
  have hx₁L := (largePart w μ R).min'_mem hL
  apply D.accept (mem_largePart.1 hx₁L).1
  have he : A.filter (· < (largePart w μ R).min' hL) = ∅ := filter_eq_empty_iff.2 fun y hy hyx =>
    absurd ((largePart w μ R).min'_le y (D.large_of_lt hx₁L hy hyx.le)) (not_le.2 hyx)
  rw [he, insert_empty, sum_singleton]
  linarith [hB.le_of_mem D.anti D.nonneg D.pos hLB hx1, D.pos]

-- The case analysis of one round: either the bundle `B` of the chores left to the last agent that
-- holds the largest remaining chore is dominated by the large chores of the new bundle `A`, or
-- `B` has three chores and the second largest remaining chore, of cost more than `4μ/9`, lies in
-- another of her bundles.
private theorem StepData.cases (D : StepData w μ R A) (hL : (largePart w μ R).Nonempty)
    {B : Finset (Fin m)} (hBL : B ⊆ largePart w μ R) (hx1 : (largePart w μ R).min' hL ∈ B)
    (hB : Good w μ B) :
    Dominated B (A ∩ largePart w μ R) ∨
      ∃ y e₁ e₂, y ∈ A ∧ y ∈ largePart w μ R ∧ y ∉ B ∧
        (∀ z ∈ largePart w μ R, z ≠ (largePart w μ R).min' hL → y ≤ z) ∧ 4 / 9 * μ < w y ∧
        (largePart w μ R).min' hL < e₁ ∧ e₁ < e₂ ∧
        B = {(largePart w μ R).min' hL, e₁, e₂} ∧ ∑ k ∈ B, w k ≤ μ := by
  set L := largePart w μ R with hLdef
  set x₁ := L.min' hL with hx₁def
  have hLB : ∀ x ∈ B, 2 / 9 * μ < w x := fun x hx => (mem_largePart.1 (hBL hx)).2
  have hx₁L : x₁ ∈ L := L.min'_mem hL
  have hx₁min : ∀ z ∈ L, x₁ ≤ z := fun z hz => L.min'_le z hz
  have hx₁max : ∀ z ∈ L, w z ≤ w x₁ := fun z hz => D.anti (hx₁min z hz)
  have hx₁R : x₁ ∈ R := (mem_largePart.1 hx₁L).1
  have hRL : ∀ z ∈ L, z ∈ R := fun z hz => (mem_largePart.1 hz).1
  have hw0 := D.nonneg
  have hμ := D.pos
  -- the largest remaining chore is in the bundle
  have hx₁A : x₁ ∈ A := D.min'_mem hL hBL hx1 hB
  have hAL : ∀ a, a ∈ A → a ∈ L → a ∈ A ∩ L := fun a ha hl => mem_inter.2 ⟨ha, hl⟩
  have hcard := hB.card_le hμ hLB
  have hcard1 : 1 ≤ B.card := card_pos.2 ⟨x₁, hx1⟩
  have hBmin : ∀ x ∈ B, x₁ ≤ x := fun x hx => hx₁min x (hBL hx)
  -- the second largest remaining chore
  have hsecond : ∀ e, e ∈ L → x₁ < e → ∃ y ∈ L, y ≠ x₁ ∧ y ≤ e ∧ (∀ z ∈ L, z ≠ x₁ → y ≤ z) ∧
      (∀ a ∈ A, a < y → a = x₁) := by
    intro e he hxe
    have hne : (L.erase x₁).Nonempty := ⟨e, mem_erase.2 ⟨hxe.ne', he⟩⟩
    refine ⟨(L.erase x₁).min' hne, mem_of_mem_erase ((L.erase x₁).min'_mem hne),
      ne_of_mem_erase ((L.erase x₁).min'_mem hne),
      (L.erase x₁).min'_le e (mem_erase.2 ⟨hxe.ne', he⟩),
      fun z hz hzx => (L.erase x₁).min'_le z (mem_erase.2 ⟨hzx, hz⟩), fun a ha hay => ?_⟩
    by_contra hax
    have haL := D.large_of_lt (mem_of_mem_erase ((L.erase x₁).min'_mem hne)) ha hay.le
    exact absurd ((L.erase x₁).min'_le a (mem_erase.2 ⟨hax, haL⟩)) (not_le.2 hay)
  rcases (by omega : B.card = 1 ∨ B.card = 2 ∨ B.card = 3 ∨ B.card = 4) with h1 | h2 | h3 | h4
  · -- one chore
    left
    obtain ⟨a, ha⟩ := card_eq_one.1 h1
    refine dominated_of_subset fun x hx => ?_
    have hxa : x = x₁ := by rw [ha] at hx hx1; rw [mem_singleton.1 hx, mem_singleton.1 hx1]
    rw [hxa]; exact hAL x₁ hx₁A hx₁L
  · -- two chores
    left
    obtain ⟨a, b, hab, hB2⟩ := card_eq_two.1 h2
    obtain ⟨e, hex, hBe⟩ : ∃ e, x₁ < e ∧ B = {x₁, e} := by
      have hx1' := hx1
      rw [hB2, mem_insert, mem_singleton] at hx1'
      rcases hx1' with h | h
      · refine ⟨b, lt_of_le_of_ne (hBmin b (by simp [hB2])) ?_, by rw [hB2, h]⟩
        rw [h]; exact hab
      · refine ⟨a, lt_of_le_of_ne (hBmin a (by simp [hB2])) ?_, by rw [hB2, h, pair_comm]⟩
        rw [h]; exact hab.symm
    have heB : e ∈ B := by rw [hBe]; simp
    have hcostB : ∑ k ∈ B, w k ≤ μ := hB.resolve_right fun h => by omega
    have hsumB : ∑ k ∈ B, w k = w x₁ + w e := by rw [hBe, sum_pair hex.ne]
    by_cases heA : e ∈ A
    · refine dominated_of_subset fun x hx => ?_
      rw [hBe, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hAL _ hx₁A hx₁L
      · exact hAL _ heA (hBL heB)
    · obtain ⟨a₂, ha₂A, ha₂e, ha₂S⟩ := D.exists_new (hRL e (hBL heB)) heA (S := {x₁}) (by
        have := sum_two_le hw0 e x₁
        linarith)
      have ha₂L := D.large_of_lt (hBL heB) ha₂A ha₂e.le
      have hd1 : Dominated {e} {a₂} := by
        have := (dominated_of_subset (empty_subset (∅ : Finset (Fin m)))).insert_le
          (notMem_empty e) (notMem_empty a₂) ha₂e.le
        simpa using this
      have hxa₂ : x₁ ≠ a₂ := fun h => ha₂S (by rw [← h]; exact mem_singleton_self _)
      have hd2 : Dominated (insert x₁ {e}) (insert x₁ {a₂}) :=
        hd1.insert_le (by simpa using hex.ne) (by simpa using hxa₂) le_rfl
      rw [hBe]
      refine hd2.trans (dominated_of_subset fun x hx => ?_)
      rw [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact hAL _ hx₁A hx₁L
      · exact hAL _ ha₂A ha₂L
  · -- three chores
    obtain ⟨a, e₁, e₂, hae₁, he₁₂, hB3⟩ := exists_sorted_three h3
    have hax : a = x₁ := by
      have hx1' := hx1
      rw [hB3, mem_insert, mem_insert, mem_singleton] at hx1'
      have hxa := hBmin a (by rw [hB3]; simp)
      rcases hx1' with h | h | h
      · exact h.symm
      · exact absurd (h ▸ hxa) (not_le.2 hae₁)
      · exact absurd (h ▸ hxa) (not_le.2 (hae₁.trans he₁₂))
    rw [hax] at hB3 hae₁
    have he₁B : e₁ ∈ B := by rw [hB3]; simp
    have he₂B : e₂ ∈ B := by rw [hB3]; simp
    have hcostB : ∑ k ∈ B, w k ≤ μ := hB.resolve_right fun h => by omega
    have hsumB : ∑ k ∈ B, w k = w x₁ + w e₁ + w e₂ := by
      have hnot : x₁ ∉ ({e₁, e₂} : Finset (Fin m)) := by
        simp [hae₁.ne, (hae₁.trans he₁₂).ne]
      rw [hB3, sum_insert hnot, sum_pair he₁₂.ne]
      ring
    have hw1 : w x₁ < 5 / 9 * μ := by linarith [hLB e₁ he₁B, hLB e₂ he₂B]
    obtain ⟨y, hyL, hyx, hye₁, hymin, hybelow⟩ := hsecond e₁ (hBL he₁B) hae₁
    have hyA : y ∈ A := by
      apply D.accept (hRL y hyL)
      have hsub : insert y (A.filter (· < y)) ⊆ {y, x₁} := insert_subset_insert y fun a ha => by
        rw [hybelow a (mem_filter.1 ha).1 (mem_filter.1 ha).2]; exact mem_singleton_self _
      have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k
      have := sum_two_le hw0 y x₁
      linarith [hx₁max y hyL]
    by_cases hI : w x₁ + w y + w e₂ ≤ 11 / 9 * μ
    · left
      obtain ⟨a₃, ha₃A, ha₃L, ha₃e, ha₃x, ha₃y⟩ : ∃ a₃ ∈ A, a₃ ∈ L ∧ a₃ ≤ e₂ ∧ a₃ ≠ x₁ ∧
          a₃ ≠ y := by
        by_cases he₂A : e₂ ∈ A
        · exact ⟨e₂, he₂A, hBL he₂B, le_rfl, (hae₁.trans he₁₂).ne',
            (lt_of_le_of_lt hye₁ he₁₂).ne'⟩
        · obtain ⟨a₃, ha₃A, ha₃e, ha₃S⟩ := D.exists_new (hRL e₂ (hBL he₂B)) he₂A
            (S := {x₁, y}) (by
              have h1 := sum_insert_le_add (s := {x₁, y}) hw0 e₂
              have h2 := sum_two_le hw0 x₁ y
              linarith)
          simp only [mem_insert, mem_singleton, not_or] at ha₃S
          exact ⟨a₃, ha₃A, D.large_of_lt (hBL he₂B) ha₃A ha₃e.le, ha₃e.le, ha₃S.1, ha₃S.2⟩
      have hd1 : Dominated {e₂} {a₃} := by
        have := (dominated_of_subset (empty_subset (∅ : Finset (Fin m)))).insert_le
          (notMem_empty e₂) (notMem_empty a₃) ha₃e
        simpa using this
      have hd2 : Dominated (insert e₁ {e₂}) (insert y {a₃}) :=
        hd1.insert_le (by simpa using he₁₂.ne) (by simpa using ha₃y.symm) hye₁
      have hd3 : Dominated (insert x₁ (insert e₁ {e₂})) (insert x₁ (insert y {a₃})) :=
        hd2.insert_le (by simp [hae₁.ne, (hae₁.trans he₁₂).ne])
          (by simp [hyx.symm, ha₃x.symm]) le_rfl
      rw [hB3]
      refine hd3.trans (dominated_of_subset fun x hx => ?_)
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hAL _ hx₁A hx₁L
      · exact hAL _ hyA hyL
      · exact hAL _ ha₃A ha₃L
    · right
      push Not at hI
      refine ⟨y, e₁, e₂, hyA, hyL, fun hyB => ?_, hymin, ?_, hae₁, he₁₂, hB3, hcostB⟩
      · rw [hB3, mem_insert, mem_insert, mem_singleton] at hyB
        rcases hyB with h | h | h
        · exact hyx h
        · rw [h] at hI; linarith
        · exact absurd (h ▸ hye₁) (not_le.2 he₁₂)
      · linarith [hLB e₁ he₁B]
  · -- four chores
    left
    obtain ⟨a, e₁, e₂, e₃, hae₁, he₁₂, he₂₃, hB4⟩ := exists_sorted_four h4
    have hax : a = x₁ := by
      have hx1' := hx1
      rw [hB4, mem_insert, mem_insert, mem_insert, mem_singleton] at hx1'
      have hxa := hBmin a (by rw [hB4]; simp)
      rcases hx1' with h | h | h | h
      · exact h.symm
      · exact absurd (h ▸ hxa) (not_le.2 hae₁)
      · exact absurd (h ▸ hxa) (not_le.2 (hae₁.trans he₁₂))
      · exact absurd (h ▸ hxa) (not_le.2 ((hae₁.trans he₁₂).trans he₂₃))
    rw [hax] at hB4 hae₁
    have he₁B : e₁ ∈ B := by rw [hB4]; simp
    have he₂B : e₂ ∈ B := by rw [hB4]; simp
    have he₃B : e₃ ∈ B := by rw [hB4]; simp
    have hne : B.Nonempty := ⟨x₁, hx1⟩
    have hmin' : B.min' hne = x₁ := le_antisymm (B.min'_le x₁ hx1) (B.le_min' hne x₁ hBmin)
    have hmax' : B.max' hne = e₃ := by
      refine le_antisymm (B.max'_le hne e₃ fun y hy => ?_) (B.le_max' e₃ he₃B)
      rw [hB4] at hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl | rfl
      · exact ((hae₁.trans he₁₂).trans he₂₃).le
      · exact (he₁₂.trans he₂₃).le
      · exact he₂₃.le
      · exact le_rfl
    have hU := hB.min'_add_max' hLB h4 hne
    rw [hmin', hmax'] at hU
    have h3w : 3 * w x₁ + w e₃ < 11 / 9 * μ := by linarith [hLB e₃ he₃B]
    obtain ⟨y, hyL, hyx, hye₁, hymin, hybelow⟩ := hsecond e₁ (hBL he₁B) hae₁
    have hyA : y ∈ A := by
      apply D.accept (hRL y hyL)
      have hsub : insert y (A.filter (· < y)) ⊆ {y, x₁} := insert_subset_insert y fun a ha => by
        rw [hybelow a (mem_filter.1 ha).1 (mem_filter.1 ha).2]; exact mem_singleton_self _
      have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k
      have := sum_two_le hw0 y x₁
      linarith [hx₁max y hyL, hw0 x₁, hw0 e₃]
    -- the third largest remaining chore
    have hne2 : ((L.erase x₁).erase y).Nonempty :=
      ⟨e₂, mem_erase.2 ⟨(lt_of_le_of_lt hye₁ he₁₂).ne', mem_erase.2 ⟨(hae₁.trans he₁₂).ne',
        hBL he₂B⟩⟩⟩
    set z := ((L.erase x₁).erase y).min' hne2 with hzdef
    have hzmem := ((L.erase x₁).erase y).min'_mem hne2
    have hzy : z ≠ y := ne_of_mem_erase hzmem
    have hzx : z ≠ x₁ := ne_of_mem_erase (mem_of_mem_erase hzmem)
    have hzL : z ∈ L := mem_of_mem_erase (mem_of_mem_erase hzmem)
    have hze₂ : z ≤ e₂ := ((L.erase x₁).erase y).min'_le e₂
      (mem_erase.2 ⟨(lt_of_le_of_lt hye₁ he₁₂).ne', mem_erase.2 ⟨(hae₁.trans he₁₂).ne', hBL he₂B⟩⟩)
    have hzA : z ∈ A := by
      apply D.accept (hRL z hzL)
      have hsub : insert z (A.filter (· < z)) ⊆ {z, x₁, y} := insert_subset_insert z fun a ha => by
        have haA := (mem_filter.1 ha).1
        have haz := (mem_filter.1 ha).2
        have haL := D.large_of_lt hzL haA haz.le
        by_contra hnot
        simp only [mem_insert, mem_singleton, not_or] at hnot
        exact absurd (((L.erase x₁).erase y).min'_le a (mem_erase.2 ⟨hnot.2, mem_erase.2
          ⟨hnot.1, haL⟩⟩)) (not_le.2 haz)
      have := sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hw0 k
      have := sum_three_le hw0 z x₁ y
      linarith [hx₁max y hyL, hx₁max z hzL, hw0 e₃]
    obtain ⟨a₄, ha₄A, ha₄L, ha₄e, ha₄x, ha₄y, ha₄z⟩ : ∃ a₄ ∈ A, a₄ ∈ L ∧ a₄ ≤ e₃ ∧ a₄ ≠ x₁ ∧
        a₄ ≠ y ∧ a₄ ≠ z := by
      by_cases he₃A : e₃ ∈ A
      · exact ⟨e₃, he₃A, hBL he₃B, le_rfl, ((hae₁.trans he₁₂).trans he₂₃).ne',
          (lt_of_le_of_lt hye₁ (he₁₂.trans he₂₃)).ne', (lt_of_le_of_lt hze₂ he₂₃).ne'⟩
      · obtain ⟨a₄, ha₄A, ha₄e, ha₄S⟩ := D.exists_new (hRL e₃ (hBL he₃B)) he₃A
          (S := {x₁, y, z}) (by
            have h1 := sum_insert_le_add (s := {x₁, y, z}) hw0 e₃
            have h2 := sum_three_le hw0 x₁ y z
            linarith [hx₁max y hyL, hx₁max z hzL])
        simp only [mem_insert, mem_singleton, not_or] at ha₄S
        exact ⟨a₄, ha₄A, D.large_of_lt (hBL he₃B) ha₄A ha₄e.le, ha₄e.le, ha₄S.1, ha₄S.2.1,
          ha₄S.2.2⟩
    have hd1 : Dominated {e₃} {a₄} := by
      have := (dominated_of_subset (empty_subset (∅ : Finset (Fin m)))).insert_le
        (notMem_empty e₃) (notMem_empty a₄) ha₄e
      simpa using this
    have hd2 : Dominated (insert e₂ {e₃}) (insert z {a₄}) :=
      hd1.insert_le (by simpa using he₂₃.ne) (by simpa using ha₄z.symm) hze₂
    have hd3 : Dominated (insert e₁ (insert e₂ {e₃})) (insert y (insert z {a₄})) :=
      hd2.insert_le (by simp [he₁₂.ne, (he₁₂.trans he₂₃).ne]) (by simp [hzy.symm, ha₄y.symm]) hye₁
    have hd4 : Dominated (insert x₁ (insert e₁ (insert e₂ {e₃})))
        (insert x₁ (insert y (insert z {a₄}))) :=
      hd3.insert_le (by simp [hae₁.ne, (hae₁.trans he₁₂).ne, ((hae₁.trans he₁₂).trans he₂₃).ne])
        (by simp [hyx.symm, hzx.symm, ha₄x.symm]) le_rfl
    rw [hB4]
    refine hd4.trans (dominated_of_subset fun x hx => ?_)
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact hAL _ hx₁A hx₁L
    · exact hAL _ hyA hyL
    · exact hAL _ hzA hzL
    · exact hAL _ ha₄A ha₄L

-- Huang and Lu's Claim 2: when the last agent's bundle `Bj` loses its largest chore `y`, which
-- costs more than `4μ/9` and at most the largest remaining chore `x₁`, and gains the two smaller
-- chores `e₁` and `e₂` of a bundle `{x₁, e₁, e₂}` of cost at most `μ`, it stays good.
private theorem good_claim_two (hw : Antitone w) (hμ : 0 < μ)
    {Bj : Finset (Fin m)} (hLj : ∀ x ∈ Bj, 2 / 9 * μ < w x) (hBj : Good w μ Bj)
    {x₁ y e₁ e₂ : Fin m} (hy : y ∈ Bj) (hmax : ∀ z ∈ Bj, w z ≤ w y) (hy4 : 4 / 9 * μ < w y)
    (hyx : w y ≤ w x₁) (he₁ : e₁ ∉ Bj) (he₂ : e₂ ∉ Bj) (he₁₂ : e₁ ≠ e₂)
    (hB : w x₁ + w e₁ + w e₂ ≤ μ) : Good w μ (Bj.erase y ∪ {e₁, e₂}) := by
  have hcard := hBj.card_le hμ hLj
  have hne4 : Bj.card ≠ 4 := fun h4 => by
    have := hBj.lt_third hw hLj h4 hy
    linarith
  have hcostj : ∑ k ∈ Bj, w k ≤ μ := hBj.resolve_right fun h => hne4 h.1
  have hdisj : Disjoint (Bj.erase y) {e₁, e₂} := by
    rw [disjoint_iff_ne]
    intro a ha b hb hab
    rw [mem_insert, mem_singleton] at hb
    rcases hb with rfl | rfl
    · exact he₁ (hab ▸ mem_of_mem_erase ha)
    · exact he₂ (hab ▸ mem_of_mem_erase ha)
  have hsum : ∑ k ∈ Bj.erase y ∪ {e₁, e₂}, w k = (∑ k ∈ Bj, w k) - w y + (w e₁ + w e₂) := by
    rw [sum_union hdisj, sum_pair he₁₂, ← add_sum_erase Bj w hy]
    ring
  have hcard_erase : (Bj.erase y).card = Bj.card - 1 := card_erase_of_mem hy
  rcases Nat.lt_or_ge Bj.card 3 with h2 | h3
  · -- at most two chores: the new bundle costs at most `μ`
    left
    have hle : ∑ k ∈ Bj.erase y, w k ≤ w y := by
      have hc : (Bj.erase y).card ≤ 1 := by omega
      rcases (Bj.erase y).eq_empty_or_nonempty with he | hne
      · rw [he, sum_empty]; linarith
      · obtain ⟨z, hz⟩ := card_eq_one.1 (le_antisymm hc (card_pos.2 hne))
        rw [hz, sum_singleton]
        exact hmax z (mem_of_mem_erase (hz ▸ mem_singleton_self z))
    rw [sum_union hdisj, sum_pair he₁₂]
    linarith
  · -- three chores: the new bundle has four chores, its largest and smallest costing little
    have h3' : Bj.card = 3 := by omega
    obtain ⟨d₁, d₂, hd₁₂, hD⟩ := card_eq_two.1 (by omega : (Bj.erase y).card = 2)
    have hd₁ : d₁ ∈ Bj.erase y := by rw [hD]; simp
    have hd₂ : d₂ ∈ Bj.erase y := by rw [hD]; simp
    have hD2 : w d₁ + w d₂ < 5 / 9 * μ := by
      have : ∑ k ∈ Bj.erase y, w k = w d₁ + w d₂ := by rw [hD, sum_pair hd₁₂]
      have := add_sum_erase Bj w hy
      linarith
    have hE2 : w e₁ + w e₂ < 5 / 9 * μ := by linarith
    right
    refine ⟨?_, fun hne => ?_⟩
    · rw [card_union_of_disjoint hdisj, card_pair he₁₂]; omega
    have hle : ∀ z ∈ Bj.erase y ∪ {e₁, e₂}, w ((Bj.erase y ∪ {e₁, e₂}).max' hne) ≤ w z :=
      fun z hz => hw ((Bj.erase y ∪ {e₁, e₂}).le_max' z hz)
    have hmin : (Bj.erase y ∪ {e₁, e₂}).min' hne ∈ Bj.erase y ∪ {e₁, e₂} :=
      (Bj.erase y ∪ {e₁, e₂}).min'_mem hne
    have hd₁C : d₁ ∈ Bj.erase y ∪ {e₁, e₂} := mem_union_left _ hd₁
    have hd₂C : d₂ ∈ Bj.erase y ∪ {e₁, e₂} := mem_union_left _ hd₂
    have he₁C : e₁ ∈ Bj.erase y ∪ {e₁, e₂} := mem_union_right _ (by simp)
    have he₂C : e₂ ∈ Bj.erase y ∪ {e₁, e₂} := mem_union_right _ (by simp)
    obtain ⟨c, hc, hceq⟩ : ∃ c, c ∈ Bj.erase y ∪ {e₁, e₂} ∧
        (Bj.erase y ∪ {e₁, e₂}).min' hne = c := ⟨_, hmin, rfl⟩
    have hcases : c = d₁ ∨ c = d₂ ∨ c = e₁ ∨ c = e₂ := by
      rcases mem_union.1 hc with h | h
      · rw [hD, mem_insert, mem_singleton] at h; tauto
      · rw [mem_insert, mem_singleton] at h; tauto
    rw [hceq]
    rcases hcases with h | h | h | h
    · rw [h]; linarith [hle d₂ hd₂C]
    · rw [h]; linarith [hle d₁ hd₁C]
    · rw [h]; linarith [hle e₂ he₂C]
    · rw [h]; linarith [hle e₁ he₁C]

-- One round keeps the invariant, when the largest remaining large chore lies in the bundle of
-- the agent `i₀` who leaves.
private theorem StepData.step_aux (D : StepData w μ R A) (hL : (largePart w μ R).Nonempty)
    {ι : Type*} [DecidableEq ι] {T : Finset ι} {P : Fin m → ι} {i₀ : ι} (hi₀ : i₀ ∈ T)
    (hP : ∀ x ∈ largePart w μ R, P x ∈ T)
    (hgood : ∀ l ∈ T, Good w μ ((largePart w μ R).filter (P · = l)))
    (hx₁ : P ((largePart w μ R).min' hL) = i₀) :
    ∃ P' : Fin m → ι, (∀ x ∈ largePart w μ R \ A, P' x ∈ T.erase i₀) ∧
      ∀ l ∈ T.erase i₀, Good w μ ((largePart w μ R \ A).filter (P' · = l)) := by
  set L := largePart w μ R with hLdef
  have hLl : ∀ x ∈ L, 2 / 9 * μ < w x := fun x hx => (mem_largePart.1 hx).2
  set B := L.filter (P · = i₀) with hBdef
  have hBL : B ⊆ L := filter_subset _ _
  have hx1B : L.min' hL ∈ B := mem_filter.2 ⟨L.min'_mem hL, hx₁⟩
  have hBgood := hgood i₀ hi₀
  have hx₁A := D.min'_mem hL hBL hx1B hBgood
  rcases D.cases hL hBL hx1B hBgood with hdom | ⟨y, e₁, e₂, hyA, hyL, hyB, hymin, hy4, hx₁e₁, he₁₂,
    hB3, hcostB⟩
  · -- the chores of `B` left out go to the bundles that the bundle's chores came from
    have hX : Dominated (B \ A) ((A ∩ L) \ B) := by
      have := hdom.sdiff
      have e : B \ (A ∩ L) = B \ A := by
        ext x
        simp only [mem_sdiff, mem_inter, not_and]
        exact ⟨fun h => ⟨h.1, fun hA => h.2 hA (hBL h.1)⟩, fun h => ⟨h.1, fun hA _ => h.2 hA⟩⟩
      rwa [e] at this
    obtain ⟨lab, hlab⟩ := Dominated.exists_split P _ (B \ A) ((A ∩ L) \ B) rfl hX
    refine ⟨fun x => if P x = i₀ then lab x else P x, fun x hx => ?_, fun l hl => ?_⟩
    · obtain ⟨hxL, hxA⟩ := mem_sdiff.1 hx
      by_cases hPx : P x = i₀
      · simp only [hPx, ↓reduceIte]
        have hxX : x ∈ (B \ A).filter (lab · = lab x) :=
          mem_filter.2 ⟨mem_sdiff.2 ⟨mem_filter.2 ⟨hxL, hPx⟩, hxA⟩, rfl⟩
        obtain ⟨y', hy', -⟩ := (hlab (lab x)).exists_le hxX
        obtain ⟨hy'1, hy'2⟩ := mem_filter.1 hy'
        obtain ⟨hy'AL, hy'B⟩ := mem_sdiff.1 hy'1
        have hy'L := (mem_inter.1 hy'AL).2
        rw [← hy'2]
        exact mem_erase.2 ⟨fun h => hy'B (mem_filter.2 ⟨hy'L, h⟩), hP y' hy'L⟩
      · simp only [hPx, ↓reduceIte]
        exact mem_erase.2 ⟨hPx, hP x hxL⟩
    · obtain ⟨hli, hlT⟩ := mem_erase.1 hl
      have heq : (L \ A).filter ((fun x => if P x = i₀ then lab x else P x) · = l) =
          (L.filter (P · = l) \ A) ∪ (B \ A).filter (lab · = l) := by
        ext x
        simp only [mem_filter, mem_sdiff, mem_union, hBdef]
        by_cases hPx : P x = i₀
        · simp only [hPx, ↓reduceIte]
          constructor
          · rintro ⟨⟨hxL, hxA⟩, h⟩; exact Or.inr ⟨⟨⟨hxL, trivial⟩, hxA⟩, h⟩
          · rintro (⟨⟨-, h⟩, -⟩ | ⟨⟨⟨hxL, -⟩, hxA⟩, h⟩)
            · exact absurd h.symm hli
            · exact ⟨⟨hxL, hxA⟩, h⟩
        · simp only [hPx, ↓reduceIte, false_and, and_false, or_false]
          tauto
      have hdisj1 : Disjoint (L.filter (P · = l) \ A) ((B \ A).filter (lab · = l)) := by
        rw [disjoint_iff_ne]
        intro a ha b hb hab
        have h1 := (mem_filter.1 (mem_sdiff.1 ha).1).2
        have h2 := (mem_filter.1 (mem_sdiff.1 (mem_filter.1 hb).1).1).2
        rw [hab] at h1
        exact hli (h1.symm.trans h2)
      have hdisj2 : Disjoint (L.filter (P · = l) \ A) (((A ∩ L) \ B).filter (P · = l)) := by
        rw [disjoint_iff_ne]
        intro a ha b hb hab
        have h1 := (mem_sdiff.1 ha).2
        have h2 := (mem_inter.1 (mem_sdiff.1 (mem_filter.1 hb).1).1).1
        rw [hab] at h1
        exact h1 h2
      have hdomN := (dominated_of_subset (le_refl (L.filter (P · = l) \ A))).union (hlab l)
        hdisj1 hdisj2
      have heq2 : (L.filter (P · = l) \ A) ∪ ((A ∩ L) \ B).filter (P · = l) =
          L.filter (P · = l) := by
        ext x
        simp only [mem_union, mem_sdiff, mem_filter, mem_inter, hBdef, not_and]
        constructor
        · rintro (⟨⟨hxL, h⟩, -⟩ | ⟨⟨⟨-, hxL⟩, -⟩, h⟩)
          · exact ⟨hxL, h⟩
          · exact ⟨hxL, h⟩
        · rintro ⟨hxL, h⟩
          by_cases hxA : x ∈ A
          · exact Or.inr ⟨⟨⟨hxA, hxL⟩, fun _ h' => hli (h.symm.trans h')⟩, h⟩
          · exact Or.inl ⟨⟨hxL, h⟩, hxA⟩
      rw [heq2] at hdomN
      rw [heq]
      exact (hgood l hlT).of_dominated D.anti D.nonneg
        (fun x hx => hLl x (mem_filter.1 hx).1) hdomN
  · -- Huang and Lu's Claim 2: the two smaller chores of `B` go to the bundle of `y`
    set x₁ := L.min' hL with hx₁def
    have hjT : P y ∈ T := hP y hyL
    have hji : P y ≠ i₀ := fun h => hyB (mem_filter.2 ⟨hyL, h⟩)
    have he₁B : e₁ ∈ B := by rw [hB3]; simp
    have he₂B : e₂ ∈ B := by rw [hB3]; simp
    refine ⟨fun x => if P x = i₀ then P y else P x, fun x hx => ?_, fun l hl => ?_⟩
    · obtain ⟨hxL, hxA⟩ := mem_sdiff.1 hx
      by_cases hPx : P x = i₀
      · simp only [hPx, ↓reduceIte]; exact mem_erase.2 ⟨hji, hjT⟩
      · simp only [hPx, ↓reduceIte]; exact mem_erase.2 ⟨hPx, hP x hxL⟩
    · obtain ⟨hli, hlT⟩ := mem_erase.1 hl
      by_cases hlj : l = P y
      · subst hlj
        set Bj := L.filter (P · = P y) with hBjdef
        have hLj : ∀ x ∈ Bj, 2 / 9 * μ < w x := fun x hx => hLl x (mem_filter.1 hx).1
        have hsub : (L \ A).filter ((fun x => if P x = i₀ then P y else P x) · = P y) ⊆
            Bj.erase y ∪ {e₁, e₂} := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          obtain ⟨hxL, hxA⟩ := mem_sdiff.1 hx1
          by_cases hPx : P x = i₀
          · have hxB : x ∈ B := mem_filter.2 ⟨hxL, hPx⟩
            rw [hB3, mem_insert, mem_insert, mem_singleton] at hxB
            rcases hxB with h | h | h
            · exact absurd (h ▸ hx₁A) hxA
            · exact mem_union_right _ (by rw [h]; simp)
            · exact mem_union_right _ (by rw [h]; simp)
          · simp only [hPx, ↓reduceIte] at hx2
            exact mem_union_left _ (mem_erase.2 ⟨fun h => hxA (h ▸ hyA), mem_filter.2 ⟨hxL, hx2⟩⟩)
        have hmax : ∀ z ∈ Bj, w z ≤ w y := fun z hz => by
          have hzL := (mem_filter.1 hz).1
          have hzx : z ≠ x₁ := fun h => hji (by rw [← (mem_filter.1 hz).2, h, hx₁])
          exact D.anti (hymin z hzL hzx)
        have hcost : w x₁ + w e₁ + w e₂ ≤ μ := by
          have hnot : x₁ ∉ ({e₁, e₂} : Finset (Fin m)) := by
            simp [hx₁e₁.ne, (hx₁e₁.trans he₁₂).ne]
          rw [hB3, sum_insert hnot, sum_pair he₁₂.ne] at hcostB
          linarith
        have hC := good_claim_two D.anti D.pos hLj (hgood (P y) hjT) (mem_filter.2 ⟨hyL, rfl⟩) hmax
          hy4 (D.anti (L.min'_le y hyL)) (fun h => hji ((mem_filter.1 h).2.symm.trans
            (mem_filter.1 he₁B).2)) (fun h => hji ((mem_filter.1 h).2.symm.trans
            (mem_filter.1 he₂B).2)) he₁₂.ne hcost
        refine hC.of_subset D.anti D.nonneg (fun x hx => ?_) hsub
        rcases mem_union.1 hx with h | h
        · exact hLj x (mem_of_mem_erase h)
        · rw [mem_insert, mem_singleton] at h
          rcases h with rfl | rfl
          · exact hLl _ (hBL he₁B)
          · exact hLl _ (hBL he₂B)
      · have hsub : (L \ A).filter ((fun x => if P x = i₀ then P y else P x) · = l) ⊆
            L.filter (P · = l) := by
          intro x hx
          obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          by_cases hPx : P x = i₀
          · simp only [hPx, ↓reduceIte] at hx2; exact absurd hx2.symm hlj
          · simp only [hPx, ↓reduceIte] at hx2
            exact mem_filter.2 ⟨(mem_sdiff.1 hx1).1, hx2⟩
        exact (hgood l hlT).of_subset D.anti D.nonneg (fun x hx => hLl x (mem_filter.1 hx).1) hsub

-- One round keeps the invariant: if the large chores still remaining split into good bundles, one
-- for each remaining agent, then those still remaining after the round split into good bundles,
-- one for each agent still remaining.
private theorem StepData.step (D : StepData w μ R A) {ι : Type*} [DecidableEq ι]
    {T : Finset ι} {P : Fin m → ι} {i₀ : ι} (hi₀ : i₀ ∈ T)
    (hP : ∀ x ∈ largePart w μ R, P x ∈ T)
    (hgood : ∀ l ∈ T, Good w μ ((largePart w μ R).filter (P · = l))) :
    ∃ P' : Fin m → ι, (∀ x ∈ largePart w μ (R \ A), P' x ∈ T.erase i₀) ∧
      ∀ l ∈ T.erase i₀, Good w μ ((largePart w μ (R \ A)).filter (P' · = l)) := by
  rw [largePart_sdiff]
  by_cases hL : (largePart w μ R).Nonempty
  · set x₁ := (largePart w μ R).min' hL
    set σ := Equiv.swap (P x₁) i₀
    have hσT : ∀ t ∈ T, σ t ∈ T := fun t ht => by
      simp only [σ, Equiv.swap_apply_def]
      split_ifs
      · exact hi₀
      · exact hP x₁ ((largePart w μ R).min'_mem hL)
      · exact ht
    refine D.step_aux hL hi₀ (P := fun x => σ (P x)) (fun x hx => hσT _ (hP x hx))
      (fun l hl => ?_) (Equiv.swap_apply_left (P x₁) i₀)
    have e : (largePart w μ R).filter ((fun x => σ (P x)) · = l) =
        (largePart w μ R).filter (P · = σ l) := by
      ext x
      simp only [mem_filter, σ, Equiv.swap_apply_eq_iff]
    rw [e]
    exact hgood _ (hσT l hl)
  · rw [not_nonempty_iff_eq_empty] at hL
    refine ⟨P, fun x hx => absurd (mem_sdiff.1 hx).1 (by rw [hL]; exact notMem_empty x),
      fun l _ => ?_⟩
    rw [hL, empty_sdiff, filter_empty]
    left
    simp [D.pos.le]

end Step

/-! ### The run of the algorithm -/

section Run

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] {m : ℕ}
  (c : ι → Fin m → ℝ) (α : ι → ℝ)

-- A bundle is accepted by the agents `T` when one of them finds its cost within her threshold.
private def Accepts (T : Finset ι) (B : Finset (Fin m)) : Prop :=
  ∃ i ∈ T, ∑ k ∈ B, c i k ≤ α i

open scoped Classical in
-- The agent who takes the bundle built from the chores `R` for the agents `T`: one who accepts it.
private noncomputable def roundAgent (T : Finset ι) (R : Finset (Fin m)) : ι :=
  if h : ∃ i ∈ T, ∑ k ∈ fillBundle (Accepts c α T) R, c i k ≤ α i then h.choose
  else Classical.arbitrary ι

-- The agents and chores remaining after `k` rounds of Huang and Lu's Algorithm 1.
private noncomputable def roundState : ℕ → Finset ι × Finset (Fin m)
  | 0 => (univ, univ)
  | k + 1 => ((roundState k).1.erase (roundAgent c α (roundState k).1 (roundState k).2),
      (roundState k).2 \ fillBundle (Accepts c α (roundState k).1) (roundState k).2)

-- The bundle of round `k`.
private noncomputable def roundBundle (k : ℕ) : Finset (Fin m) :=
  fillBundle (Accepts c α (roundState c α k).1) (roundState c α k).2

private theorem roundState_succ (k : ℕ) : roundState c α (k + 1) =
    ((roundState c α k).1.erase (roundAgent c α (roundState c α k).1 (roundState c α k).2),
      (roundState c α k).2 \ roundBundle c α k) := rfl

omit [Fintype ι] [DecidableEq ι] in
-- Some remaining agent accepts the bundle: the whole bundle was accepted when its last chore was
-- added.
private theorem roundAgent_spec (hα : ∀ i, 0 ≤ α i) {T : Finset ι} (hT : T.Nonempty)
    (R : Finset (Fin m)) : roundAgent c α T R ∈ T ∧
      ∑ k ∈ fillBundle (Accepts c α T) R, c (roundAgent c α T R) k ≤ α (roundAgent c α T R) := by
  classical
  have hex : ∃ i ∈ T, ∑ k ∈ fillBundle (Accepts c α T) R, c i k ≤ α i := by
    rcases (fillBundle (Accepts c α T) R).eq_empty_or_nonempty with he | hne
    · obtain ⟨i, hi⟩ := hT
      exact ⟨i, hi, by rw [he, sum_empty]; exact hα i⟩
    · set A := fillBundle (Accepts c α T) R
      have hk := (mem_fillBundle (Accepts c α T) R (A.max' hne)).1 (A.max'_mem hne)
      have he : insert (A.max' hne) (A.filter (· < A.max' hne)) = A := by
        ext x
        simp only [mem_insert, mem_filter]
        constructor
        · rintro (rfl | ⟨hx, -⟩)
          · exact A.max'_mem hne
          · exact hx
        · intro hx
          rcases (A.le_max' x hx).lt_or_eq with h | h
          · exact Or.inr ⟨hx, h⟩
          · exact Or.inl h
      rw [he] at hk
      exact hk.2
  simp only [roundAgent, hex, ↓reduceDIte]
  exact hex.choose_spec

private theorem roundState_fst_card (hα : ∀ i, 0 ≤ α i) :
    ∀ k, k ≤ Fintype.card ι → (roundState c α k).1.card = Fintype.card ι - k := by
  intro k
  induction k with
  | zero => intro _; simp [roundState]
  | succ k ih =>
    intro hk
    have hne : (roundState c α k).1.Nonempty := card_pos.1 (by rw [ih (by omega)]; omega)
    rw [roundState_succ, card_erase_of_mem (roundAgent_spec c α hα hne _).1, ih (by omega)]
    omega

private theorem roundState_fst_anti {j k : ℕ} (h : j ≤ k) :
    (roundState c α k).1 ⊆ (roundState c α j).1 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [roundState_succ]; exact (erase_subset _ _).trans ih

private theorem roundState_snd_anti {j k : ℕ} (h : j ≤ k) :
    (roundState c α k).2 ⊆ (roundState c α j).2 := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [roundState_succ]; exact sdiff_subset.trans ih

private theorem roundState_fst_nonempty (hα : ∀ i, 0 ≤ α i) {k : ℕ} (hk : k < Fintype.card ι) :
    (roundState c α k).1.Nonempty :=
  card_pos.1 (by rw [roundState_fst_card c α hα k hk.le]; omega)

-- The agent of round `k` is not among the agents remaining later.
private theorem roundAgent_notMem {j k : ℕ} (hjk : j < k) :
    roundAgent c α (roundState c α j).1 (roundState c α j).2 ∉ (roundState c α k).1 := fun h => by
  have := roundState_fst_anti c α (Nat.succ_le_of_lt hjk) h
  rw [roundState_succ] at this
  exact (notMem_erase _ _) this

-- The bundles of different rounds are disjoint.
private theorem disjoint_roundBundle {j k : ℕ} (hjk : j < k) :
    Disjoint (roundBundle c α j) (roundBundle c α k) := by
  have h1 : roundBundle c α k ⊆ (roundState c α (j + 1)).2 :=
    (fillBundle_subset _ _).trans (roundState_snd_anti c α (Nat.succ_le_of_lt hjk))
  rw [roundState_succ] at h1
  exact disjoint_of_subset_right h1 disjoint_sdiff

-- A chore no longer remaining after `k` rounds was in the bundle of an earlier round.
private theorem exists_mem_roundBundle {g : Fin m} :
    ∀ k, g ∉ (roundState c α k).2 → ∃ j < k, g ∈ roundBundle c α j := by
  intro k
  induction k with
  | zero => intro h; simp [roundState] at h
  | succ k ih =>
    intro h
    by_cases hk : g ∈ (roundState c α k).2
    · rw [roundState_succ, mem_sdiff] at h
      push Not at h
      exact ⟨k, Nat.lt_succ_self k, h hk⟩
    · obtain ⟨j, hj, hg⟩ := ih hk
      exact ⟨j, Nat.lt_succ_of_lt hj, hg⟩

-- Huang and Lu's Theorem 1 on instances in which all agents rank the chores alike, costs being
-- nonincreasing in the index: with thresholds `11/9` times maximin shares `μ i` (given by
-- partitions all of whose bundles cost agent `i` at most `μ i`), the run allocates every chore.
-- The last agent `ω` is in every round; a remaining chore costing her at most `2μ/9` would make
-- every bundle cost her more than `μ` (Lemma 3), and her large chores keep splitting into good
-- bundles, one for each remaining agent (Lemma 4), so none remain at the end.
private theorem roundState_snd_eq_empty (hanti : ∀ i, Antitone (c i)) (hnn : ∀ i k, 0 ≤ c i k)
    (μ : ι → ℝ) (hα : ∀ i, α i = 11 / 9 * μ i)
    (hpart : ∀ i, ∃ P : Fin m → ι, ∀ j, ∑ k ∈ univ.filter (P · = j), c i k ≤ μ i) :
    (roundState c α (Fintype.card ι)).2 = ∅ := by
  classical
  set n := Fintype.card ι with hn
  have hn1 : 1 ≤ n := Fintype.card_pos
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    obtain ⟨P, hP⟩ := hpart i
    exact (sum_nonneg fun k _ => hnn i k).trans (hP (Classical.arbitrary ι))
  have hα0 : ∀ i, 0 ≤ α i := fun i => by rw [hα]; linarith [hμ0 i]
  set ω := roundAgent c α (roundState c α (n - 1)).1 (roundState c α (n - 1)).2 with hωdef
  have hωT : ∀ k ≤ n - 1, ω ∈ (roundState c α k).1 := fun k hk =>
    roundState_fst_anti c α hk
      (roundAgent_spec c α hα0 (roundState_fst_nonempty c α hα0 (by omega)) _).1
  -- a chore left out of a bundle would have made the chores before it cost `ω` too much
  have hrej : ∀ k ≤ n - 1, ∀ x ∈ (roundState c α k).2, x ∉ roundBundle c α k →
      11 / 9 * μ ω < ∑ j ∈ insert x ((roundBundle c α k).filter (· < x)), c ω j := by
    intro k hk x hx hxA
    by_contra hle
    push Not at hle
    exact hxA ((mem_fillBundle _ _ x).2 ⟨hx, ω, hωT k hk, by rw [hα]; exact hle⟩)
  obtain ⟨P₀, hP₀⟩ := hpart ω
  have hsingle : ∀ k, c ω k ≤ μ ω := fun k =>
    (single_le_sum (fun j _ => hnn ω j)
      (mem_filter.2 ⟨mem_univ k, rfl⟩ : k ∈ univ.filter (P₀ · = P₀ k))).trans (hP₀ (P₀ k))
  rcases (hμ0 ω).lt_or_eq with hμ | hμ
  · have D : ∀ k ≤ n - 1, StepData (c ω) (μ ω) (roundState c α k).2 (roundBundle c α k) :=
      fun k hk => ⟨hanti ω, hnn ω, hμ, fillBundle_subset _ _, hrej k hk⟩
    -- Lemma 4: the large chores of `ω` still remaining split into good bundles
    have hinv : ∀ k ≤ n, ∃ P : Fin m → ι,
        (∀ x ∈ largePart (c ω) (μ ω) (roundState c α k).2, P x ∈ (roundState c α k).1) ∧
        ∀ l ∈ (roundState c α k).1,
          Good (c ω) (μ ω) ((largePart (c ω) (μ ω) (roundState c α k).2).filter (P · = l)) := by
      intro k
      induction k with
      | zero =>
        intro _
        refine ⟨P₀, fun x _ => by simp [roundState], fun l _ => Or.inl ?_⟩
        refine le_trans (sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun j _ _ => hnn ω j)
          (hP₀ l)
        exact mem_filter.2 ⟨mem_univ x, (mem_filter.1 hx).2⟩
      | succ k ih =>
        intro hk
        obtain ⟨P, hP, hgood⟩ := ih (by omega)
        obtain ⟨P', hP', hgood'⟩ := (D k (by omega)).step
          (roundAgent_spec c α hα0 (roundState_fst_nonempty c α hα0 (by omega)) _).1 hP hgood
        exact ⟨P', hP', hgood'⟩
    obtain ⟨P, hP, -⟩ := hinv n le_rfl
    have hTn : (roundState c α n).1 = ∅ :=
      card_eq_zero.1 (by rw [roundState_fst_card c α hα0 n le_rfl]; exact Nat.sub_self _)
    apply eq_empty_of_forall_notMem
    intro g hg
    by_cases hgl : 2 / 9 * μ ω < c ω g
    · have := hP g (mem_largePart.2 ⟨hg, hgl⟩)
      rw [hTn] at this
      exact notMem_empty _ this
    · -- Lemma 3: then every bundle costs `ω` more than `μ ω`, more than all chores together
      push Not at hgl
      have hbig : ∀ k ∈ range n, μ ω < ∑ j ∈ roundBundle c α k, c ω j := fun k hk => by
        have hkn := mem_range.1 hk
        have hgk : g ∈ (roundState c α k).2 := roundState_snd_anti c α hkn.le hg
        have hgA : g ∉ roundBundle c α k := fun h => by
          have := roundState_snd_anti c α (Nat.succ_le_of_lt hkn) hg
          rw [roundState_succ, mem_sdiff] at this
          exact this.2 h
        have h1 := hrej k (by omega) g hgk hgA
        have h2 := sum_insert_le_add (s := (roundBundle c α k).filter (· < g)) (hnn ω) g
        have h3 := sum_le_sum_of_subset_of_nonneg (filter_subset (· < g) (roundBundle c α k))
          fun j _ _ => hnn ω j
        linarith
      have hsum := sum_lt_sum_of_nonempty (nonempty_range_iff.2 (by omega)) hbig
      rw [sum_const, card_range, nsmul_eq_mul] at hsum
      have hdisj : (range n : Set ℕ).PairwiseDisjoint (roundBundle c α) := fun j _ k _ hjk => by
        rcases lt_or_gt_of_ne hjk with h | h
        · exact disjoint_roundBundle c α h
        · exact (disjoint_roundBundle c α h).symm
      rw [← sum_biUnion hdisj] at hsum
      have h4 := sum_le_sum_of_subset_of_nonneg (subset_univ ((range n).biUnion (roundBundle c α)))
        fun j _ _ => hnn ω j
      have h5 : ∑ k, c ω k ≤ n * μ ω := by
        rw [← sum_fiberwise univ P₀ (c ω)]
        calc ∑ j, ∑ k ∈ univ.filter (P₀ · = j), c ω k ≤ ∑ _j : ι, μ ω :=
              sum_le_sum fun j _ => hP₀ j
          _ = n * μ ω := by rw [sum_const, card_univ, nsmul_eq_mul]
      linarith
  · -- `ω` has maximin share `0`, so all chores cost her nothing and the first bundle takes them
    have hzero : ∀ k, c ω k = 0 := fun k => le_antisymm (hμ ▸ hsingle k) (hnn ω k)
    have hall : ∀ x, x ∈ roundBundle c α 0 := fun x => by
      by_contra hx
      have := hrej 0 (Nat.zero_le _) x (by simp [roundState]) hx
      simp only [hzero, sum_const_zero, ← hμ, mul_zero, lt_self_iff_false] at this
    have h1 : (roundState c α 1).2 = ∅ := by
      rw [roundState_succ]
      exact sdiff_eq_empty_iff_subset.2 fun x _ => hall x
    exact subset_empty.1 (h1 ▸ roundState_snd_anti c α hn1)

omit [Fintype ι] in
-- On such instances some allocation gives every agent a bundle costing her at most `11/9` times
-- `μ i`: give each bundle of the run to the agent who took it.
private theorem exists_allocation_of_antitone [Finite ι] (hanti : ∀ i, Antitone (c i))
    (hnn : ∀ i k, 0 ≤ c i k) (μ : ι → ℝ)
    (hpart : ∀ i, ∃ P : Fin m → ι, ∀ j, ∑ k ∈ univ.filter (P · = j), c i k ≤ μ i) :
    ∃ A : Fin m → ι, ∀ i, ∑ k ∈ univ.filter (A · = i), c i k ≤ 11 / 9 * μ i := by
  classical
  have := Fintype.ofFinite ι
  set α : ι → ℝ := fun i => 11 / 9 * μ i with hαdef
  set n := Fintype.card ι
  have hμ0 : ∀ i, 0 ≤ μ i := fun i => by
    obtain ⟨P, hP⟩ := hpart i
    exact (sum_nonneg fun k _ => hnn i k).trans (hP (Classical.arbitrary ι))
  have hα0 : ∀ i, 0 ≤ α i := fun i => by simp only [hαdef]; linarith [hμ0 i]
  have hempty := roundState_snd_eq_empty c α hanti hnn μ (fun i => rfl) hpart
  have hex : ∀ g : Fin m, ∃ k, k < n ∧ g ∈ roundBundle c α k := fun g => by
    obtain ⟨j, hj, hg⟩ := exists_mem_roundBundle c α n (by rw [hempty]; exact notMem_empty g)
    exact ⟨j, hj, hg⟩
  set ag : ℕ → ι := fun k => roundAgent c α (roundState c α k).1 (roundState c α k).2 with hagdef
  have hagT : ∀ k < n, ag k ∈ (roundState c α k).1 := fun k hk =>
    (roundAgent_spec c α hα0 (roundState_fst_nonempty c α hα0 hk) _).1
  refine ⟨fun g => ag (Nat.find (hex g)), fun i => ?_⟩
  rcases (univ.filter (fun g => ag (Nat.find (hex g)) = i)).eq_empty_or_nonempty with he | ⟨g₀, hg₀⟩
  · rw [he, sum_empty]; exact hα0 i
  · set k₀ := Nat.find (hex g₀)
    have hk₀ : k₀ < n := (Nat.find_spec (hex g₀)).1
    have hag : ag k₀ = i := (mem_filter.1 hg₀).2
    have hsub : univ.filter (fun g => ag (Nat.find (hex g)) = i) ⊆ roundBundle c α k₀ :=
      fun g hg => by
        have h1 : ag (Nat.find (hex g)) = ag k₀ := (mem_filter.1 hg).2.trans hag.symm
        have hspec := Nat.find_spec (hex g)
        have heq : Nat.find (hex g) = k₀ := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with h | h
          · have hm : ag (Nat.find (hex g)) ∈ (roundState c α k₀).1 := by
              rw [h1]; exact hagT k₀ hk₀
            exact roundAgent_notMem c α h hm
          · have hm : ag k₀ ∈ (roundState c α (Nat.find (hex g))).1 := by
              rw [← h1]; exact hagT _ hspec.1
            exact roundAgent_notMem c α h hm
        rw [← heq]
        exact hspec.2
    have hspec := (roundAgent_spec c α hα0 (roundState_fst_nonempty c α hα0 hk₀)
      (roundState c α k₀).2).2
    calc ∑ k ∈ univ.filter (fun g => ag (Nat.find (hex g)) = i), c i k
        ≤ ∑ k ∈ roundBundle c α k₀, c i k :=
          sum_le_sum_of_subset_of_nonneg hsub fun j _ _ => hnn i j
      _ ≤ α i := by rw [← hag]; exact hspec
      _ = 11 / 9 * μ i := rfl

end Run

/-! ### The chores maximin share -/

section ChoreMaximinShare

variable {ι γ : Type*} [Fintype ι] [Fintype γ] [DecidableEq γ] [DecidableEq ι] [Nonempty ι]

/-- **Chores maximin share.** Let agent $i$ have a cost $c_i(g)$ for each chore $g$ of a finite
set, and the sum of its chores' costs for a bundle. Her maximin share is
$\mu_i = \min_A \max_j c_i(A_j)$, the least, over all allocations $A$ of the chores to the agents,
of the largest cost to her of a bundle $A_j$ (empty bundles allowed): the least cost she can
guarantee by choosing the allocation. The costs here are real numbers of any sign.

Source: X. Huang and P. Lu, *An algorithmic framework for approximating maximin share allocation
of chores*, EC '21, 630–631, Section 2 (numbering of arXiv:1907.04505v4, the version read), where
costs are nonnegative. -/
noncomputable def choreMaximinShare (c : ι → γ → ℝ) (i : ι) : ℝ :=
  haveI : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  (Finset.univ.image (fun A : γ → ι =>
    (Finset.univ.image (fun j : ι => bundleValue c i (bundle A j))).max'
      (Finset.image_nonempty.mpr Finset.univ_nonempty))).min'
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

/-- **An allocation bounds the chores maximin share.** An allocation all of whose bundles cost
agent `i` at most `t` shows that her chores maximin share is at most `t`. -/
theorem choreMaximinShare_le_of_forall_le (c : ι → γ → ℝ) (i : ι) (A : γ → ι) {t : ℝ}
    (h : ∀ j, bundleValue c i (bundle A j) ≤ t) : choreMaximinShare c i ≤ t := by
  unfold choreMaximinShare
  refine le_trans (Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A))) ?_
  apply Finset.max'_le
  intro y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact h j

/-- **The chores maximin share is attained.** Some allocation gives agent `i` at most her chores
maximin share in every bundle. -/
theorem exists_forall_le_choreMaximinShare (c : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, bundleValue c i (bundle A j) ≤ choreMaximinShare c i := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold choreMaximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.min'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue c i (bundle A j)).max'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  apply Finset.le_max'
  exact Finset.mem_image_of_mem _ (Finset.mem_univ j)

-- An allocation all of whose bundles agent `i` values at least `t` gives `t ≤` her maximin share.
private theorem le_maximinShare_of_forall_le (v : ι → γ → ℝ) (i : ι) (A : γ → ι) {t : ℝ}
    (h : ∀ j, t ≤ bundleValue v i (bundle A j)) : t ≤ maximinShare v i := by
  unfold maximinShare
  refine le_trans ?_ (Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ A)))
  apply Finset.le_min'
  intro y hy
  obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
  exact h j

-- Some allocation gives agent `i` at least her maximin share in every bundle.
private theorem exists_forall_maximinShare_le (v : ι → γ → ℝ) (i : ι) :
    ∃ A : γ → ι, ∀ j, maximinShare v i ≤ bundleValue v i (bundle A j) := by
  have : Nonempty (γ → ι) := ⟨fun _ => Classical.choice inferInstance⟩
  unfold maximinShare
  obtain ⟨A, -, hA⟩ := Finset.mem_image.mp (Finset.max'_mem
    (Finset.univ.image fun A : γ → ι =>
      (Finset.univ.image fun j : ι => bundleValue v i (bundle A j)).min'
        (Finset.image_nonempty.mpr Finset.univ_nonempty))
    (Finset.image_nonempty.mpr Finset.univ_nonempty))
  refine ⟨A, fun j => ?_⟩
  rw [← hA]
  exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ j))

/-- **The chores maximin share is minus the maximin share of the negated costs.** The chores
maximin share for costs `c` is minus the maximin share for the values `-c`. -/
theorem choreMaximinShare_eq_neg_maximinShare (c : ι → γ → ℝ) (i : ι) :
    choreMaximinShare c i = -maximinShare (fun j g => -c j g) i := by
  have hneg : ∀ (A : γ → ι) j, bundleValue (fun j g => -c j g) i (bundle A j) =
      -bundleValue c i (bundle A j) := fun A j => by
    simp only [bundleValue, sum_neg_distrib]
  apply le_antisymm
  · obtain ⟨A, hA⟩ := exists_forall_maximinShare_le (fun j g => -c j g) i
    refine choreMaximinShare_le_of_forall_le c i A fun j => ?_
    have := hA j
    rw [hneg] at this
    linarith
  · obtain ⟨A, hA⟩ := exists_forall_le_choreMaximinShare c i
    have := le_maximinShare_of_forall_le (fun j g => -c j g) i A (t := -choreMaximinShare c i)
      fun j => by rw [hneg]; linarith [hA j]
    linarith

/-- **Eleven-ninths maximin share allocations of chores.** For nonnegative costs `c`, some
allocation gives every agent a bundle costing her at most `11/9` times her chores maximin share.

Source's version: Huang and Lu's Theorem 1, for additive costs on chores. They reduce to instances
in which all agents rank the chores alike (their Lemma 1, proved in Appendix A with Algorithm 4
and Lemma 9). On those they run Algorithm 1 with thresholds `11/9` times the maximin shares
(Lemma 2) and show that it allocates every chore. Chores costing the last agent at most `2/9` of
her maximin share are handled by Lemma 3. Lemma 4 handles the larger ones by keeping them in good
bundles, rearranged by swaps and moves (Claims 1 and 2, Appendix B). Here the reduction to
ordered instances is applied to the values `-c`. Derived here: in the cases of Claim 1 the
rearrangement is replaced by a comparison of sets of chores by counting and a splitting lemma.

Source: X. Huang and P. Lu, *An algorithmic framework for approximating maximin share allocation
of chores*, EC '21, 630–631, Theorem 1 with Lemmas 1–4, Algorithms 1 and 4, Lemma 9 and Claims 1
and 2 (numbering of arXiv:1907.04505v4, the version read). -/
theorem exists_bundleValue_le_eleven_ninths_choreMaximinShare (c : ι → γ → ℝ)
    (hc : ∀ i g, 0 ≤ c i g) :
    ∃ A : γ → ι, ∀ i, bundleValue c i (bundle A i) ≤ 11 / 9 * choreMaximinShare c i := by
  classical
  set v : ι → γ → ℝ := fun j g => -c j g with hvdef
  obtain ⟨hord, hmms, -, htransfer⟩ := ordered_instance_reduction v
  choose σ hσ using fun i => (hord i).2
  -- the ordered instance's costs, largest first
  set c' : ι → Fin (Fintype.card γ) → ℝ := fun i k => -orderedValuation v i (Fin.rev k)
    with hc'def
  have hc'σ : ∀ i k, c' i k = c i (σ i (Fin.rev k)) := fun i k => by
    change -orderedValuation v i (Fin.rev k) = _
    rw [hσ i (Fin.rev k), hvdef, neg_neg]
  have hanti : ∀ i, Antitone (c' i) := fun i a b hab => by
    simp only [hc'def, neg_le_neg_iff]
    exact (hord i).1 (Fin.rev_le_rev.2 hab)
  have hnn : ∀ i k, 0 ≤ c' i k := fun i k => by rw [hc'σ]; exact hc i _
  have hpart : ∀ i, ∃ P : Fin (Fintype.card γ) → ι,
      ∀ j, ∑ k ∈ univ.filter (P · = j), c' i k ≤ choreMaximinShare c i := fun i => by
    obtain ⟨A₀, hA₀⟩ := exists_forall_le_choreMaximinShare c i
    refine ⟨fun k => A₀ (σ i (Fin.rev k)), fun j => ?_⟩
    refine le_trans (le_of_eq ?_) (hA₀ j)
    rw [bundleValue, bundle]
    exact sum_equiv (Fin.revPerm.trans (σ i)) (by simp) (fun k _ => by simp [hc'σ])
  obtain ⟨A'', hA''⟩ := exists_allocation_of_antitone c' hanti hnn (choreMaximinShare c ·) hpart
  have hval : ∀ i, 11 / 9 * maximinShare (orderedValuation v) i ≤
      value (orderedValuation v) (fun k => A'' (Fin.rev k)) i := fun i => by
    have hlink := choreMaximinShare_eq_neg_maximinShare c i
    rw [hmms i, ← hvdef] at *
    have hsum : value (orderedValuation v) (fun k => A'' (Fin.rev k)) i =
        -∑ k ∈ univ.filter (A'' · = i), c' i k := by
      rw [value, bundleValue, bundle, ← sum_neg_distrib]
      exact sum_equiv Fin.revPerm (by simp) (fun k _ => by simp [hc'def])
    rw [hsum]
    have := hA'' i
    linarith
  refine ⟨choosingAllocation v fun k => A'' (Fin.rev k), fun i => ?_⟩
  have h := htransfer (11 / 9) _ hval i
  have hlink := choreMaximinShare_eq_neg_maximinShare c i
  have hneg : value v (choosingAllocation v fun k => A'' (Fin.rev k)) i =
      -bundleValue c i (bundle (choosingAllocation v fun k => A'' (Fin.rev k)) i) := by
    simp only [value, bundleValue, hvdef, sum_neg_distrib]
  rw [hneg] at h
  rw [hlink]
  linarith

end ChoreMaximinShare

end MathlibExt.GameTheory.FairDivision.Indivisible

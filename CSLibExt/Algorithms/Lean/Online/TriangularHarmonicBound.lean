/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Online.MatchingLowerBound
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.Field.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Order.Interval.Finset.Fin
import Mathlib.Data.List.FinRange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A harmonic upper bound for online bipartite matching on triangular instances

For a permutation `π` of the `n` offline vertices, the triangular instance `triangular π` has `n`
arrivals: arrival `k` is adjacent to the offline vertices `π k, π (k + 1), …, π (n - 1)`, listed in
increasing order. Its perfect matching sends arrival `k` to `π k`. Averaged over all `n!`
permutations, every deterministic online matcher matches at most `n - s (H n - H s)` arrivals, for
every `s ≤ n` (`harmonic_upper_bound_triangular`).

## Implementation notes

* **The run.** `usedAfter A π k` lists the offline vertices used after the first `k` arrivals, and
  `matched_triangular` identifies its final length with main's `matched`.
* **Waste.** Position `j` is wasted when `π j` is still unused after arrival `j`; no later arrival
  lists `π j`, so every position is either used or wasted (`length_usedAfter_add_wastedBelow`).
* **Counting.** After arrival `k`, at most `1 + w` of the vertices `π k, …, π (n - 1)` are used,
  where `w` counts the wasted positions below `k` (`le_card_laterVertices_sdiff`).
* **Symmetry.** Exchanging positions `k` and `j ≥ k` of `π` keeps arrivals `0, …, k` and the run
  through arrival `k`, so `π k` is left unused as often as any later vertex
  (`card_mul_sum_notMem`).
* **Recursion.** With `E k` the total over all permutations of the wasted positions below `k`,
  `(n - k) E (k + 1) ≥ (n - k - 1) (E k + n!)` (`waste_step`), solved by
  `E k ≥ n! (n - k) (H n - H (n - k))` (`waste_ge`).

## References

* R. M. Karp, U. V. Vazirani and V. V. Vazirani, *An optimal algorithm for on-line bipartite
  matching*, Proceedings of the 22nd ACM Symposium on Theory of Computing (STOC), 1990, Section 3
  (the instances `(T, π)` and the symmetry of Lemma 13), read in Vazirani's own copy. The bound is
  derived here.
-/

@[expose] public section

namespace Cslib.Algorithms.Lean.Online.TriangularHarmonicBound

open MatchingLowerBound
open Finset

variable {n : ℕ}

-- Arrival `k` of the triangular instance: the left vertices of position at least `k`, in increasing
-- order.
@[nolint docBlame]
def arrival (π : Equiv.Perm (Fin n)) (k : ℕ) : List (Fin n) :=
  (List.finRange n).filter fun i => k ≤ (π.symm i : ℕ)

-- The triangular instance of `π`: arrivals `0, …, n - 1`.
@[nolint docBlame]
def triangular (π : Equiv.Perm (Fin n)) : List (List (Fin n)) :=
  (List.range n).map (arrival π)

private theorem mem_arrival {π : Equiv.Perm (Fin n)} {k : ℕ} {i : Fin n} :
    i ∈ arrival π k ↔ k ≤ (π.symm i : ℕ) := by
  simp [arrival]

-- The left vertices used after the first `k` arrivals.
@[nolint docBlame]
private def usedAfter (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) : ℕ → List (Fin n)
  | 0 => []
  | k + 1 =>
    match A.choose ((List.range k).map (arrival π)) (arrival π k) with
    | some i => if i ∈ arrival π k ∧ i ∉ usedAfter A π k then i :: usedAfter A π k
        else usedAfter A π k
    | none => usedAfter A π k

private theorem usedAfter_succ_cases (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    usedAfter A π (k + 1) = usedAfter A π k ∨
      ∃ i, i ∈ arrival π k ∧ i ∉ usedAfter A π k ∧
        usedAfter A π (k + 1) = i :: usedAfter A π k := by
  simp only [usedAfter]
  split
  · split_ifs with h
    · exact Or.inr ⟨_, h.1, h.2, rfl⟩
    · exact Or.inl rfl
  · exact Or.inl rfl

private theorem subset_usedAfter_succ (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) (k : ℕ) :
    usedAfter A π k ⊆ usedAfter A π (k + 1) := by
  rcases usedAfter_succ_cases A π k with h | ⟨i, -, -, h⟩
  · rw [h]
  · rw [h]; exact List.subset_cons_self _ _

private theorem usedAfter_mono (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) {k l : ℕ}
    (h : k ≤ l) :
    usedAfter A π k ⊆ usedAfter A π l := by
  induction h with
  | refl => exact List.Subset.refl _
  | step _ ih => exact List.Subset.trans ih (subset_usedAfter_succ A π _)

private theorem nodup_usedAfter (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) :
    ∀ k, (usedAfter A π k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rcases usedAfter_succ_cases A π k with h | ⟨i, -, hi, h⟩
    · rw [h]; exact nodup_usedAfter A π k
    · rw [h]; exact List.nodup_cons.2 ⟨hi, nodup_usedAfter A π k⟩

private theorem length_usedAfter_le (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) :
    ∀ k, (usedAfter A π k).length ≤ k
  | 0 => le_rfl
  | k + 1 => by
    rcases usedAfter_succ_cases A π k with h | ⟨i, -, -, h⟩
    · rw [h]; exact (length_usedAfter_le A π k).trans (Nat.le_succ k)
    · rw [h, List.length_cons]; exact Nat.succ_le_succ (length_usedAfter_le A π k)

-- A vertex added at step `k` lies in arrival `k`.
private theorem mem_usedAfter_succ {A : OnlineMatcher n} {π : Equiv.Perm (Fin n)} {k : ℕ}
    {v : Fin n} (h : v ∈ usedAfter A π (k + 1)) :
    v ∈ usedAfter A π k ∨ k ≤ (π.symm v : ℕ) := by
  rcases usedAfter_succ_cases A π k with h' | ⟨i, hi, -, h'⟩
  · rw [h'] at h; exact Or.inl h
  · rw [h'] at h
    rcases List.mem_cons.1 h with rfl | h
    · exact Or.inr (mem_arrival.1 hi)
    · exact Or.inl h

-- Once arrivals stop listing `v`, its membership is settled.
private theorem mem_usedAfter_iff_of_le {A : OnlineMatcher n} {π : Equiv.Perm (Fin n)} {v : Fin n}
    {k : ℕ} (hk : (π.symm v : ℕ) + 1 ≤ k) :
    v ∈ usedAfter A π k ↔ v ∈ usedAfter A π ((π.symm v : ℕ) + 1) := by
  induction k, hk using Nat.le_induction with
  | base => exact Iff.rfl
  | succ k hk ih =>
    refine ⟨fun h => ?_, fun h => subset_usedAfter_succ A π k (ih.2 h)⟩
    rcases mem_usedAfter_succ h with h | h
    · exact ih.1 h
    · omega

private theorem length_triangular (π : Equiv.Perm (Fin n)) : (triangular π).length = n := by
  simp [triangular]

-- Arrival `k` lists `π k`: the triangular instance has the perfect matching `k ↦ π k`.
theorem isPerfect_triangular (π : Equiv.Perm (Fin n)) : IsPerfect (triangular π) (List.ofFn π) := by
  refine ⟨List.nodup_ofFn_ofInjective π.injective,
    List.forall₂_iff_get.2 ⟨by simp [triangular], ?_⟩⟩
  intro i h₁ h₂
  simp only [List.get_eq_getElem, List.getElem_ofFn, triangular, List.getElem_map,
    List.getElem_range, mem_arrival, Equiv.symm_apply_apply, le_refl]

-- Running the online matcher on the triangular instance uses exactly the vertices of
-- `usedAfter A π n`.
private theorem matched_triangular (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) :
    matched A [] [] (triangular π) = (usedAfter A π n).length := by
  suffices h : ∀ m k, k + m = n →
      matched A ((List.range k).map (arrival π)) (usedAfter A π k)
          (((List.range n).drop k).map (arrival π)) + (usedAfter A π k).length =
        (usedAfter A π n).length by
    simpa [triangular, usedAfter] using h n 0 (by omega)
  intro m
  induction m with
  | zero =>
    intro k hk
    have hk' : k = n := by omega
    subst hk'
    rw [List.drop_eq_nil_of_le (by simp)]
    simp [matched]
  | succ m ih =>
    intro k hk
    have hkn : k < n := by omega
    have hdrop : (List.range n).drop k = k :: (List.range n).drop (k + 1) := by
      rw [List.drop_eq_getElem_cons (by simpa using hkn)]
      simp
    have hhist : (List.range k).map (arrival π) ++ [arrival π k] =
        (List.range (k + 1)).map (arrival π) := by
      simp [List.range_succ]
    have ih' := ih (k + 1) (by omega)
    rw [hdrop, List.map_cons, matched]
    simp only [usedAfter] at ih'
    split
    · rename_i i hi
      simp only [hi] at ih'
      split_ifs with hc
      · rw [ite_eq_left hc, List.length_cons] at ih'
        rw [hhist]
        omega
      · rw [ite_eq_right hc] at ih'
        rw [hhist]
        exact ih'
    · rename_i hi
      simp only [hi] at ih'
      rw [hhist]
      exact ih'

-- Arrival `l` depends only on the positions below `l`.
private theorem arrival_congr {π π' : Equiv.Perm (Fin n)} {l : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) < l → π j = π' j) : arrival π l = arrival π' l := by
  unfold arrival
  congr 1
  funext i
  have key : ∀ (σ τ : Equiv.Perm (Fin n)), (∀ j : Fin n, (j : ℕ) < l → σ j = τ j) →
      (σ.symm i : ℕ) < l → (τ.symm i : ℕ) < l := by
    intro σ τ hστ hlt
    have : τ (σ.symm i) = i := by rw [← hστ _ hlt, Equiv.apply_symm_apply]
    rw [← this, Equiv.symm_apply_apply]
    exact hlt
  have h' : ∀ j : Fin n, (j : ℕ) < l → π' j = π j := fun j hj => (h j hj).symm
  by_cases h1 : l ≤ (π.symm i : ℕ)
  · have : l ≤ (π'.symm i : ℕ) := by
      by_contra hc
      exact absurd (key π' π h' (by omega)) (by omega)
    simp [h1, this]
  · have : ¬ l ≤ (π'.symm i : ℕ) := by
      have := key π π' h (by omega)
      omega
    simp [h1, this]

-- The vertices used after `l ≤ k + 1` arrivals depend only on the positions below `k`.
private theorem usedAfter_congr (A : OnlineMatcher n) {π π' : Equiv.Perm (Fin n)} {k : ℕ}
    (h : ∀ j : Fin n, (j : ℕ) < k → π j = π' j) :
    ∀ l ≤ k + 1, usedAfter A π l = usedAfter A π' l
  | 0, _ => rfl
  | l + 1, hl => by
    have harr : ∀ m ≤ l, arrival π m = arrival π' m := fun m hm =>
      arrival_congr fun j hj => h j (by omega)
    have hhist : (List.range l).map (arrival π) = (List.range l).map (arrival π') :=
      List.map_congr_left fun m hm => harr m (by simp at hm; omega)
    have ih := usedAfter_congr A h l (by omega)
    simp only [usedAfter, hhist, harr l le_rfl, ih]

-- The positions below `k` whose vertex is not used by the end of their own arrival.
@[nolint docBlame]
private def wastedBelow (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) (k : ℕ) : ℕ :=
  (univ.filter fun j : Fin n => (j : ℕ) < k ∧ π j ∉ usedAfter A π (j + 1)).card

private theorem wastedBelow_mono (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) {k l : ℕ}
    (h : k ≤ l) :
    wastedBelow A π k ≤ wastedBelow A π l :=
  card_le_card fun j hj => by
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    exact ⟨by omega, hj.2⟩

private theorem wastedBelow_zero (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) :
    wastedBelow A π 0 = 0 := by
  simp [wastedBelow]

private theorem wastedBelow_succ (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k < n) :
    wastedBelow A π (k + 1) = wastedBelow A π k +
      if π ⟨k, hk⟩ ∈ usedAfter A π (k + 1) then 0 else 1 := by
  unfold wastedBelow
  have : (univ.filter fun j : Fin n => (j : ℕ) < k + 1 ∧ π j ∉ usedAfter A π (j + 1)) =
      (univ.filter fun j : Fin n => (j : ℕ) < k ∧ π j ∉ usedAfter A π (j + 1)) ∪
        (univ.filter fun j : Fin n => j = ⟨k, hk⟩ ∧ π j ∉ usedAfter A π (j + 1)) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_union, Fin.ext_iff]
    constructor
    · rintro ⟨h1, h2⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 h1 with h | h
      · exact Or.inl ⟨h, h2⟩
      · exact Or.inr ⟨h, h2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · exact ⟨by omega, h2⟩
  rw [this, card_union_of_disjoint]
  · congr 1
    split_ifs with h
    · rw [card_eq_zero, filter_eq_empty_iff]
      rintro j - ⟨rfl, h'⟩
      exact h' h
    · rw [card_eq_one]
      refine ⟨⟨k, hk⟩, ?_⟩
      ext j
      simp only [mem_filter, mem_univ, true_and, mem_singleton]
      constructor
      · exact fun h' => h'.1
      · rintro rfl
        exact ⟨rfl, h⟩
  · rw [disjoint_filter]
    rintro j - ⟨h1, -⟩ ⟨rfl, -⟩
    simp at h1

-- Every position is either used, through its vertex, or wasted.
private theorem length_usedAfter_add_wastedBelow (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) :
    (usedAfter A π n).length + wastedBelow A π n = n := by
  rw [← List.toFinset_card_of_nodup (nodup_usedAfter A π n)]
  have h1 : (usedAfter A π n).toFinset.card =
      (univ.filter fun j : Fin n => π j ∈ usedAfter A π (j + 1)).card := by
    symm
    refine card_equiv π fun j => ?_
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset]
    have := mem_usedAfter_iff_of_le (A := A) (π := π) (v := π j) (k := n)
      (by simp only [Equiv.symm_apply_apply]; omega)
    simp only [Equiv.symm_apply_apply] at this
    exact this.symm
  have h2 : wastedBelow A π n =
      (univ.filter fun j : Fin n => ¬ π j ∈ usedAfter A π (j + 1)).card := by
    unfold wastedBelow
    congr 1
    ext j
    simp
  rw [h1, h2, card_filter_add_card_filter_not, card_univ, Fintype.card_fin]

-- The left vertices of position at least `k`.
@[nolint docBlame]
private def laterVertices (π : Equiv.Perm (Fin n)) (k : ℕ) : Finset (Fin n) :=
  univ.filter fun v => k ≤ (π.symm v : ℕ)

private theorem card_laterVertices (π : Equiv.Perm (Fin n)) {k : ℕ} (hk : k < n) :
    (laterVertices π k).card = n - k := by
  have : (laterVertices π k).card = (Ici (⟨k, hk⟩ : Fin n)).card := by
    symm
    refine card_equiv π fun j => ?_
    simp [laterVertices, Fin.le_def]
  rw [this, Fin.card_Ici]

-- After arrival `k`, few of the later vertices are used.
private theorem le_card_laterVertices_sdiff (A : OnlineMatcher n) (π : Equiv.Perm (Fin n)) {k : ℕ}
    (hk : k < n) : n - k ≤
      (laterVertices π k \ (usedAfter A π (k + 1)).toFinset).card + 1 + wastedBelow A π k := by
  set U := (usedAfter A π (k + 1)).toFinset with hU
  set N := laterVertices π k with hN
  have hcardN : N.card = n - k := card_laterVertices π hk
  have hcardU : U.card ≤ k + 1 :=
    (List.toFinset_card_le _).trans (length_usedAfter_le A π (k + 1))
  have hs1 : (N \ U).card + (N ∩ U).card = N.card := card_sdiff_add_card_inter N U
  have hs2 : (U ∩ N).card + (U \ N).card = U.card := card_inter_add_card_sdiff U N
  have hUN : (U \ N).card + wastedBelow A π k = k := by
    have e1 : (U \ N).card =
        (univ.filter fun j : Fin n => (j : ℕ) < k ∧ π j ∈ usedAfter A π (j + 1)).card := by
      symm
      refine card_equiv π fun j => ?_
      by_cases hj : (j : ℕ) < k
      · have := mem_usedAfter_iff_of_le (A := A) (π := π) (v := π j) (k := k + 1)
          (by simp only [Equiv.symm_apply_apply]; omega)
        simp only [Equiv.symm_apply_apply] at this
        simp [hU, hN, laterVertices, hj, this]
      · simp [hU, hN, laterVertices, hj]
    have e2 : (Iio (⟨k, hk⟩ : Fin n)).card = k := Fin.card_Iio _
    have hsplit := card_filter_add_card_filter_not (s := Iio (⟨k, hk⟩ : Fin n))
      (fun j : Fin n => π j ∈ usedAfter A π (j + 1))
    have ha : (Iio (⟨k, hk⟩ : Fin n)).filter (fun j : Fin n => π j ∈ usedAfter A π (j + 1)) =
        univ.filter fun j : Fin n => (j : ℕ) < k ∧ π j ∈ usedAfter A π (j + 1) := by
      ext j; simp [Fin.lt_def]
    have hb : (Iio (⟨k, hk⟩ : Fin n)).filter (fun j : Fin n => π j ∉ usedAfter A π (j + 1)) =
        univ.filter fun j : Fin n => (j : ℕ) < k ∧ π j ∉ usedAfter A π (j + 1) := by
      ext j; simp [Fin.lt_def]
    rw [e1, wastedBelow, ← ha, ← hb, hsplit, e2]
  rw [inter_comm] at hs2
  omega

-- Averaging over the permutations: for a set chosen from the positions below `k`, the vertex
-- of position `k` lies outside it as often as any later vertex does.
private theorem card_mul_sum_notMem (k : ℕ) (hk : k < n) (F : Equiv.Perm (Fin n) → Finset (Fin n))
    (hF : ∀ π π' : Equiv.Perm (Fin n), (∀ j : Fin n, (j : ℕ) < k → π j = π' j) → F π = F π') :
    (n - k) * ∑ π : Equiv.Perm (Fin n), (if π ⟨k, hk⟩ ∈ F π then 0 else 1) =
      ∑ π : Equiv.Perm (Fin n), (laterVertices π k \ F π).card := by
  set k' : Fin n := ⟨k, hk⟩ with hk'
  have h1 : ∀ π : Equiv.Perm (Fin n), (laterVertices π k \ F π).card =
      ∑ j ∈ Ici k', (if π j ∈ F π then 0 else 1) := by
    intro π
    have : (laterVertices π k \ F π).card = ((Ici k').filter fun j => π j ∉ F π).card := by
      symm
      refine card_equiv π fun j => ?_
      simp [laterVertices, hk', Fin.le_def]
    rw [this, card_filter]
    refine sum_congr rfl fun j _ => ?_
    split_ifs <;> simp_all
  have h2 : ∀ j ∈ Ici k', ∑ π : Equiv.Perm (Fin n), (if π j ∈ F π then 0 else 1) =
      ∑ π : Equiv.Perm (Fin n), (if π k' ∈ F π then 0 else 1) := by
    intro j hj
    rw [← Equiv.sum_comp (Equiv.mulRight (Equiv.swap k' j))]
    refine sum_congr rfl fun π _ => ?_
    have hF' : F (π * Equiv.swap k' j) = F π := by
      refine hF _ _ fun i hi => ?_
      have hik : i ≠ k' := fun h => by
        rw [h, hk'] at hi
        exact lt_irrefl _ hi
      have hij : i ≠ j := fun h => by
        rw [mem_Ici, Fin.le_def, hk'] at hj
        rw [h] at hi
        exact absurd hj (by simp only; omega)
      rw [Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hik hij]
    rw [Equiv.coe_mulRight, Equiv.Perm.mul_apply, Equiv.swap_apply_right, hF']
  rw [sum_congr rfl fun π _ => h1 π, sum_comm, sum_congr rfl h2, sum_const, Fin.card_Ici]
  rfl

private theorem card_univ_perm : (univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
  rw [card_univ, Fintype.card_perm, Fintype.card_fin]

-- One more arrival: the total waste grows by at least the expected share of the later vertices
-- left unused.
private theorem waste_step (A : OnlineMatcher n) {k : ℕ} (hk : k < n) :
    ((n - k - 1 : ℕ) : ℝ) * (∑ π : Equiv.Perm (Fin n), (wastedBelow A π k : ℝ) + n.factorial) ≤
      ((n - k : ℕ) : ℝ) * ∑ π : Equiv.Perm (Fin n), (wastedBelow A π (k + 1) : ℝ) := by
  set k' : Fin n := ⟨k, hk⟩
  set U : Equiv.Perm (Fin n) → Finset (Fin n) := fun π => (usedAfter A π (k + 1)).toFinset
  have hsym := card_mul_sum_notMem k hk U
    (fun π π' h => by simp only [U]; rw [usedAfter_congr A h (k + 1) le_rfl])
  set Sr : ℝ := ∑ π : Equiv.Perm (Fin n), ((if π k' ∈ U π then 0 else 1 : ℕ) : ℝ)
  have hE1 : ∑ π : Equiv.Perm (Fin n), (wastedBelow A π (k + 1) : ℝ) =
      ∑ π : Equiv.Perm (Fin n), (wastedBelow A π k : ℝ) + Sr := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun π _ => ?_
    rw [wastedBelow_succ A π hk, Nat.cast_add]
    simp only [U, List.mem_toFinset, k']
  have hsym' : ((n - k : ℕ) : ℝ) * Sr =
      ∑ π : Equiv.Perm (Fin n), ((laterVertices π k \ U π).card : ℝ) := by
    have := congrArg (Nat.cast : ℕ → ℝ) hsym
    push_cast at this
    simp only [Sr]
    push_cast
    exact this
  have hcnt : ∑ π : Equiv.Perm (Fin n), (((n - k : ℕ) : ℝ) - 1 - wastedBelow A π k) ≤
      ∑ π : Equiv.Perm (Fin n), ((laterVertices π k \ U π).card : ℝ) := by
    refine sum_le_sum fun π _ => ?_
    have := le_card_laterVertices_sdiff A π hk
    have h' : ((n - k : ℕ) : ℝ) ≤ ((laterVertices π k \ U π).card : ℝ) + 1 + wastedBelow A π k := by
      exact_mod_cast this
    linarith
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, card_univ_perm, nsmul_eq_mul,
    nsmul_eq_mul, mul_one] at hcnt
  have hnk : ((n - k - 1 : ℕ) : ℝ) = ((n - k : ℕ) : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n - k), Nat.cast_one]
  rw [hE1, hnk]
  nlinarith [hsym', hcnt]

-- The total waste before arrival `k`, against the harmonic numbers.
private theorem waste_ge (A : OnlineMatcher n) : ∀ k ≤ n,
    (n.factorial : ℝ) * ((n - k : ℕ) : ℝ) * ((harmonic n : ℝ) - harmonic (n - k)) ≤
      ∑ π : Equiv.Perm (Fin n), (wastedBelow A π k : ℝ)
  | 0, _ => by simp [wastedBelow_zero]
  | k + 1, hk => by
    have ih := waste_ge A k (by omega)
    have step := waste_step A (k := k) (by omega)
    obtain ⟨m, hm⟩ : ∃ m, n - (k + 1) = m := ⟨_, rfl⟩
    have hm1 : n - k = m + 1 := by omega
    have hm2 : n - k - 1 = m := by omega
    rw [hm2] at step
    rw [hm1] at ih step
    rw [hm]
    have hH : (harmonic (m + 1) : ℝ) = harmonic m + ((m : ℝ) + 1)⁻¹ := by
      rw [harmonic_succ]; push_cast; ring
    rw [hH] at ih
    have hm0 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hinv : ((m : ℝ) + 1) * ((m : ℝ) + 1)⁻¹ = 1 := mul_inv_cancel₀ hm0.ne'
    push_cast at ih step
    set E0 := ∑ π : Equiv.Perm (Fin n), (wastedBelow A π k : ℝ)
    set E1 := ∑ π : Equiv.Perm (Fin n), (wastedBelow A π (k + 1) : ℝ)
    set F : ℝ := (n.factorial : ℝ)
    set D : ℝ := (harmonic n : ℝ) - harmonic m
    have hF : 0 ≤ F := by positivity
    have hmn : (0 : ℝ) ≤ m := by positivity
    -- ih : F * (m + 1) * (D - (m+1)⁻¹) ≤ E0, i.e. F * ((m+1) * D - 1) ≤ E0
    have ih' : F * (((m : ℝ) + 1) * D - 1) ≤ E0 := by
      have : F * ((m : ℝ) + 1) * ((harmonic n : ℝ) - (harmonic m + ((m : ℝ) + 1)⁻¹)) =
          F * (((m : ℝ) + 1) * D - 1) := by
        simp only [D]; linear_combination (-F) * hinv
      linarith
    have key : (m : ℝ) * (F * (((m : ℝ) + 1) * D - 1) + F) ≤ (m : ℝ) * (E0 + F) :=
      mul_le_mul_of_nonneg_left (by linarith) hmn
    have : ((m : ℝ) + 1) * (F * (m : ℝ) * D) ≤ ((m : ℝ) + 1) * E1 := by nlinarith
    exact le_of_mul_le_mul_left this hm0

-- The average number of arrivals matched on the triangular instances.
theorem sum_matched_triangular_le (A : OnlineMatcher n) {s : ℕ} (hs : s ≤ n) :
    (∑ π : Equiv.Perm (Fin n), (matched A [] [] (triangular π) : ℝ)) / n.factorial ≤
      n - s * ((harmonic n : ℝ) - harmonic s) := by
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast Nat.factorial_pos n
  have hm : ∀ π : Equiv.Perm (Fin n),
      (matched A [] [] (triangular π) : ℝ) = n - wastedBelow A π n := by
    intro π
    have := length_usedAfter_add_wastedBelow A π
    rw [matched_triangular]
    have : ((usedAfter A π n).length : ℝ) + wastedBelow A π n = n := by exact_mod_cast this
    linarith
  have hge := waste_ge A (n - s) (by omega)
  rw [show n - (n - s) = s by omega] at hge
  have hmono : ∑ π : Equiv.Perm (Fin n), (wastedBelow A π (n - s) : ℝ) ≤
      ∑ π : Equiv.Perm (Fin n), (wastedBelow A π n : ℝ) :=
    sum_le_sum fun π _ => by exact_mod_cast wastedBelow_mono A π (by omega)
  rw [div_le_iff₀ hfac, sum_congr rfl fun π _ => hm π, sum_sub_distrib, sum_const, card_univ_perm,
    nsmul_eq_mul]
  nlinarith

/-- **Harmonic upper bound for deterministic algorithms on permuted triangular instances.** Let
$n \ge 1$. For a permutation $\sigma$ of the offline vertices $\{0, \dots, n - 1\}$, let
$\mathcal{T}_\sigma$ be the online bipartite matching instance with $n$ arrivals in which arrival
$k$, for $0 \le k \le n - 1$, is adjacent to the offline vertices
$\sigma(k), \sigma(k + 1), \dots, \sigma(n - 1)$, listed in increasing order. A deterministic online
bipartite matching algorithm $A$ proposes, on each arrival, an offline vertex or none, from the
neighbour lists seen so far, and a proposal of an unmatched neighbour is accepted. Then each
$\mathcal{T}_\sigma$ has a perfect matching, and for every such $A$ and every $s$ with
$0 \le s \le n$, the average over all $n!$ permutations $\sigma$ of the number of arrivals that $A$
matches on $\mathcal{T}_\sigma$ is at most $n - s(H_n - H_s)$, where $H_m = \sum_{j=1}^{m} 1/j$ is
the $m$-th harmonic number. The bound does not use $n \ge 1$, which the statement keeps from the
page.

Source: the instances are those of R. M. Karp, U. V. Vazirani and V. V. Vazirani, "An optimal
algorithm for on-line bipartite matching", STOC 1990, Section 3, read in Vazirani's own copy. The
bound is derived here. -/
theorem harmonic_upper_bound_triangular {n : ℕ} (_hn : 1 ≤ n) (A : OnlineMatcher n) {s : ℕ}
    (hs : s ≤ n) :
    (∀ π : Equiv.Perm (Fin n), IsPerfect (triangular π) (List.ofFn π)) ∧
      (∑ π : Equiv.Perm (Fin n), (matched A [] [] (triangular π) : ℝ)) / n.factorial ≤
        n - s * ((harmonic n : ℝ) - harmonic s) :=
  ⟨isPerfect_triangular, sum_matched_triangular_le A hs⟩

end Cslib.Algorithms.Lean.Online.TriangularHarmonicBound

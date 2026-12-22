/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Databases.ThresholdAlgorithm

/-!
# Fagin's algorithm for top-k aggregation

This file extends `CSLibExt.Databases.ThresholdAlgorithm` without changing it.

Fagin's algorithm (FA) reads graded sorted lists (`GradedLists`) by sorted access in parallel, one
round per position, until at least `k` objects have been seen in every list
(`GradedLists.seenAll`, the matches). It then finds by random access the aggregate grade of every
object seen and returns `k` objects seen of highest aggregate grade, resolving ties arbitrarily
(`IsTopKAmong`). As for the threshold algorithm, the stopping condition is checked only after
complete rounds.

## Main results

* `GradedLists.aggregate_le_of_notMem_seen_of_mem_seenAll`: for a monotone aggregation function,
  an object not yet seen has aggregate grade at most that of every object seen in every list.
* `GradedLists.isTopK_of_le_card_seenAll`: for a monotone aggregation function, once at least `k`
  objects have been seen in every list, every top-`k` choice among the objects seen is a top-`k`
  answer.
* `GradedLists.le_card_seenAll`: with at least one list and `k ≤ N`, at least `k` objects have
  been seen in every list after `N` rounds, so FA stops after at most `N` rounds.

## References

* R. Fagin, A. Lotem and M. Naor, *Optimal aggregation algorithms for middleware*, J. Comput.
  System Sci. 66 (2003), 614–656.
* R. Fagin, A. Lotem and M. Naor, *Optimal aggregation algorithms for middleware*,
  arXiv:cs/0204046 (2002), Section 3.
-/

@[expose] public section

namespace Cslib.Databases

namespace GradedLists

variable {α : Type*} {N m : ℕ} (D : GradedLists α N m) [DecidableEq α]

/-- **Objects seen in every list.** For graded sorted lists and $d \in \mathbb{N}$, the objects
seen in the first $d$ rounds of sorted access in parallel that lie at a position below $d$ of
every list: the matches of Fagin's algorithm. -/
def seenAll (d : ℕ) : Finset α :=
  (D.seen d).filter fun x => ∀ i, ((D.list i).symm x : ℕ) < d

variable {D}

theorem mem_seenAll {d : ℕ} {x : α} :
    x ∈ D.seenAll d ↔ x ∈ D.seen d ∧ ∀ i, ((D.list i).symm x : ℕ) < d :=
  Finset.mem_filter

theorem seenAll_subset_seen (d : ℕ) : D.seenAll d ⊆ D.seen d :=
  Finset.filter_subset _ _

/-- **Unseen objects score at most the matches.** Let the aggregation function $t$ be
nondecreasing in each coordinate on $[0, 1]^m$. If an object $z$ has not been seen in the first
$d$ rounds and an object $w$ has been seen in every list in those rounds, then the aggregate grade
of $z$ is at most that of $w$. -/
theorem aggregate_le_of_notMem_seen_of_mem_seenAll {t : (Fin m → ℝ) → ℝ}
    (ht : MonotoneOn t (Set.Icc 0 1)) {d : ℕ} {z w : α} (hz : z ∉ D.seen d)
    (hw : w ∈ D.seenAll d) : D.aggregate t z ≤ D.aggregate t w := by
  refine ht (D.grades_mem_Icc fun _ => z) (D.grades_mem_Icc fun _ => w) fun i => ?_
  have hpi : (D.list i).symm w ≤ (D.list i).symm z := by
    rw [mem_seen, not_exists] at hz
    have h₁ := (mem_seenAll.mp hw).2 i
    exact Fin.le_iff_val_le_val.2 (by have := hz i; omega)
  simpa using D.antitone_grade i hpi

/-- **Correctness of Fagin's algorithm.** Let the aggregation function $t$ be nondecreasing in
each coordinate on $[0, 1]^m$. If after $d$ rounds of sorted access in parallel at least $k$
objects have been seen in every list, then every top-$k$ choice for the aggregate grade among the
objects seen in those rounds is a top-$k$ answer. Compare Fagin, Lotem and Naor, *Optimal
aggregation algorithms for middleware*, arXiv:cs/0204046 (2002), Section 3. -/
theorem isTopK_of_le_card_seenAll {t : (Fin m → ℝ) → ℝ} (ht : MonotoneOn t (Set.Icc 0 1))
    {d k : ℕ} (hk : k ≤ (D.seenAll d).card) {Y : Finset α}
    (hY : IsTopKAmong (D.aggregate t) k (D.seen d) Y) : IsTopK (D.aggregate t) k Y := by
  obtain ⟨-, hYc, hYd⟩ := hY
  have hkS : k ≤ (D.seen d).card := hk.trans (Finset.card_le_card (seenAll_subset_seen d))
  have hYk : Y.card = k := by rw [hYc, min_eq_left hkS]
  refine ⟨hYk, fun y hy z hz => ?_⟩
  by_cases hzs : z ∈ D.seen d
  · exact hYd y hy z hzs hz
  by_cases hM : D.seenAll d ⊆ Y
  · -- `Y` has `k` elements and contains all the matches, so it consists of matches.
    have hEq : D.seenAll d = Y := Finset.eq_of_subset_of_card_le hM (by omega)
    exact aggregate_le_of_notMem_seen_of_mem_seenAll ht hzs (by rw [hEq]; exact hy)
  · obtain ⟨w, hw, hwY⟩ := Finset.not_subset.1 hM
    exact (aggregate_le_of_notMem_seen_of_mem_seenAll ht hzs hw).trans
      (hYd y hy w (seenAll_subset_seen d hw) hwY)

/-- **Fagin's algorithm stops.** With at least one list and $k \le N$, after $N$ rounds of sorted
access in parallel at least $k$ objects have been seen in every list. -/
theorem le_card_seenAll (hm : 0 < m) {k : ℕ} (hk : k ≤ N) : k ≤ (D.seenAll N).card := by
  have hsub : Finset.univ.image (D.list ⟨0, hm⟩) ⊆ D.seenAll N := by
    intro x _
    rw [mem_seenAll, mem_seen]
    exact ⟨⟨⟨0, hm⟩, ((D.list ⟨0, hm⟩).symm x).isLt⟩, fun i => ((D.list i).symm x).isLt⟩
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injective _ (D.list _).injective, Finset.card_univ,
    Fintype.card_fin] at this
  omega

end GradedLists

end Cslib.Databases

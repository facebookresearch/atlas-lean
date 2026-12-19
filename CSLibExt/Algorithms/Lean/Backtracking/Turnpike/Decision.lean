/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Backtracking.Turnpike.Isometries

/-!
# Exact distance data versus containment

`PartialDigestSupersetFeasible` requires only containment of the input multiset and at
most the given number of points. At full pair count, counting forces equality and ties
the two problems together; outside that slice, a yes-instance of containment need not be
an exact realization. No complexity or uniqueness claim follows from this equivalence.
-/

public section
namespace Cslib.Algorithms.Lean.Turnpike
open Int.Turnpike Finset MetaMathlibExt.Complexity.NPComplete.PartialDigestSuperset

/-- **Every exact realization witnesses multiset containment.** The converse does not
hold without additional hypotheses, even for a positive input distance.

Source: the existing definition of `PartialDigestSupersetFeasible`, applied here. -/
theorem superset_of_nonempty {n : ℕ} {ds : List ℕ} (h : (reconstruct n ds).Nonempty) :
    PartialDigestSupersetFeasible (ds,n) := by
  obtain ⟨P,size,data⟩ := (exists_iff ..).mp h; exact ⟨P,size.le,data.ge⟩

/-- **Exact reconstruction agrees with the existing superset decision at full pair
count.** For `n ≥ 2`, a witness with fewer than `n` distinct points cannot supply this
many occurrences. For zero or one point the stipulated number of observations is zero
and the appropriate normalized witness is returned directly.

Source: counting bridge proved here from `PartialDigestSuperset.distances` and the exact solver. -/
theorem full_count_iff (n : ℕ) (ds : List ℕ) (count : ds.length = n.choose 2) :
    (reconstruct n ds).Nonempty ↔ PartialDigestSupersetFeasible (ds,n) := by
  refine ⟨superset_of_nonempty,?_⟩; rintro ⟨P,cap,contains⟩
  change P.card ≤ n at cap; change (ds : Multiset ℕ) ≤ distances P at contains
  have pc : (distances P).card = P.card.choose 2 := card_spectrum P
  have lower := Multiset.card_le_card contains; rw [Multiset.coe_card,count,pc] at lower
  have eq : (ds : Multiset ℕ) = distances P := Multiset.eq_of_le_of_card_le contains (by
    rw [pc,Multiset.coe_card,count]; exact Nat.choose_le_choose 2 cap)
  apply (exists_iff ..).mpr
  cases n with
  | zero => exact ⟨P,Nat.eq_zero_of_le_zero cap,eq.symm⟩
  | succ n =>
    cases n with
    | zero => have nil : ds = [] := List.length_eq_zero_iff.mp (by simpa using count)
              exact ⟨{0},card_singleton _,by simp [nil,distances]⟩
    | succ m =>
      refine ⟨P,?_,eq.symm⟩; by_contra! wrong
      have small := Nat.choose_le_choose 2 (show P.card ≤ m+1 by omega)
      have step : (m+2).choose 2 = (m+1).choose 2 + (m+1) := by
        rw [Nat.choose_succ_succ,Nat.choose_one_right,add_comm]
      change (m+2).choose 2 ≤ _ at lower; omega

/-- **Containment can succeed with missing observations.** One gap of length one
can be contained in the distances of at most three points, but no set of exactly three
distinct points has only one pairwise gap occurrence.

Source: explicit example separating equality from containment, verified here. -/
theorem sparse_separation : PartialDigestSupersetFeasible ([1],3) ∧
    reconstruct 3 ([1] : List ℕ) = ∅ := by
  constructor
  · refine ⟨{0,1},by decide,?_⟩; change ({1} : Multiset ℕ) ≤ distances {0,1}
    apply Multiset.singleton_le.mpr; apply Multiset.mem_map.mpr
    exact ⟨(0,1),by decide,rfl⟩
  · apply Finset.eq_empty_iff_forall_notMem.mpr; intro P m
    obtain ⟨_,size,data⟩ := (mem_reconstruct ..).mp m
    have cnt := card_spectrum P; rw [spectrum_eq_distances,data,size] at cnt; contradiction

end Cslib.Algorithms.Lean.Turnpike

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Sorting.ItemSwap
public import Mathlib.Data.List.NodupEquivFin
public import Mathlib.Data.List.Sort

/-!
# Sorting a raw list by its item weights

Label the input items by their original positions. Sorting those IDs by the underlying
weights gives a target arrangement without requiring callers to supply a permutation.
The generic solver minimizes the bill for that particular target even with ties. For
distinct input weights the nondecreasing goal is unique, so this also solves the
ordinary minimum-cost sorting problem against all scripts that sort the values.
-/

public section
namespace Cslib.Algorithms.Lean.ItemSwap
open Equiv List

/-- **Interpret an explicit permutation list as a placement from slots to item IDs.**
The inverse is an actual index lookup. No choice of an inverse function is needed.

Source: `List.Nodup.getEquivOfForallMemList` applied to the full list of IDs. -/
@[expose] def layout {n} (l : List (Fin n)) (h : l.Perm (finRange n)) : Equiv.Perm (Fin n) :=
  let len : n = l.length := by simpa using h.length_eq.symm
  (finCongr len).trans ((h.nodup_iff.mpr (nodup_finRange n)).getEquivOfForallMemList l
    (fun x => h.mem_iff.mpr (mem_finRange x)))

/-- **Recover the original list of IDs by reading the placement at successive slots.**

Source: correctness of the executable list-to-placement adapter here. -/
theorem layout_read {n} (l : List (Fin n)) (h : l.Perm (finRange n)) :
    (finRange n).map (layout l h) = l := by
  apply List.ext_getElem
  · simpa using h.length_eq.symm
  · intro i ha hb; simp only [getElem_map,getElem_finRange]; rfl

/-- **Target permutation for sorting by weight.** The merge sort is used only to specify
the target arrangement. It does not select or price the arbitrary swaps.

Source: Mathlib list merge sort followed by the placement adapter here. -/
@[expose] def sortedGoal (x : List ℕ) : Equiv.Perm (Fin x.length) :=
  layout ((finRange x.length).mergeSort (fun a b => x.get a ≤ x.get b)) (mergeSort_perm ..)

/-- **Weights in slot order after an actual placement.**

Source: reading original item weights via the slot-to-item permutation. -/
@[expose] def values (x : List ℕ) (p : Equiv.Perm (Fin x.length)) :=
  ((finRange x.length).map p).map x.get

/-- **The target really sorts the original values.** No strict inequality on adjacent
values is required when the inputs contain ties.

Source: sortedness of merge sort applied to original item IDs. -/
theorem sortedGoal_sorted (x : List ℕ) : (values x (sortedGoal x)).Pairwise (· ≤ ·) := by
  rw [values,sortedGoal,layout_read]; apply pairwise_map.mpr
  have sorted := pairwise_mergeSort (le := fun a b : Fin x.length => decide (x.get a ≤ x.get b))
    (fun a b c h k => decide_eq_true ((of_decide_eq_true h).trans (of_decide_eq_true k)))
    (fun a b => by simp only [Bool.or_eq_true,decide_eq_true_eq]; exact le_total ..)
    (finRange x.length)
  simpa only [decide_eq_true_eq] using sorted

/-- **Cheapest sorting script on original item IDs.** For repeated weights this targets
the identified items in the order specified by `sortedGoal`; the objective does not
silently allow equal-weight items to exchange identities for free.

Source: executable list interface to the additive sorting objective in
Aizu Online Judge, problem ALDS1_6_D, "Minimum Cost Sort",
https://onlinejudge.u-aizu.ac.jp/problems/ALDS1_6_D, accessed 21 December 2026. -/
@[expose] def sortValues (x : List ℕ) := solve x.get 1 (sortedGoal x)

/-- **With distinct weights the script is cheapest among all scripts producing any
nondecreasing output.** Its bill is the sum of prices of the original items exchanged
at each step, regardless of where the items have moved in the meantime.

Source: list-level optimality proved here from permutation optimality and uniqueness
of a sorted ordering of distinct keys. -/
theorem sortValues_spec (x : List ℕ) (nd : x.Nodup) :
    let (v,s) := sortValues x
    (values x (replay 1 s)).Pairwise (· ≤ ·) ∧ bill x.get s = v ∧
      ∀ t, (values x (replay 1 t)).Pairwise (· ≤ ·) → v ≤ bill x.get t := by
  obtain ⟨dest,cost,_,optimal⟩ := solve_spec x.get 1 (sortedGoal x)
  change (values x (replay 1 (sortValues x).2)).Pairwise _ ∧ _
  rw [show replay 1 (sortValues x).2 = sortedGoal x from dest]
  refine ⟨sortedGoal_sorted _,cost,?_⟩; intro t ordered; apply optimal t
  let p : Equiv.Perm (Fin x.length) := replay 1 t; let q := sortedGoal x
  have perm : (values x p).Perm (values x q) :=
    (p.map_finRange_perm.trans q.map_finRange_perm.symm).map x.get
  have same : values x p = values x q := perm.eq_of_pairwise' ordered (sortedGoal_sorted _)
  apply Equiv.ext; intro i; apply nd.get_inj_iff.mp
  have read (r : Equiv.Perm (Fin x.length)) : (values x r)[i.val]? = some (x.get (r i)) := by
    simp [values,i.isLt]
  have eq := congrArg (fun l : List ℕ => l[i.val]?) same; rwa [read,read,Option.some.injEq] at eq

end Cslib.Algorithms.Lean.ItemSwap

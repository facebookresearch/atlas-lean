/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Enumerative.StirlingLuckyDisplacement
import Mathlib.Data.List.GetD
import Mathlib.Data.List.OfFn

/-!
# Computing Stirling lucky sets from parking assignments

A proposed assignment determines the lucky set once every car is verified to take the first
available spot at or above its preference.
-/

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

namespace MetaMathlibExt

private theorem parkSpotsFrom_eq_of_greedy {m k : ℕ} (f p : Fin k → Fin m)
    (occ : Finset (Fin m))
    (h : ∀ i, f i ≤ p i ∧ p i ∉ occ ∧ (∀ j < i, p j ≠ p i) ∧
      ∀ q, f i ≤ q → q < p i → q ∈ occ ∨ ∃ j < i, p j = q) :
    parkSpotsFrom (List.ofFn f) occ = List.ofFn p := by
  induction k generalizing occ with
  | zero => simp [parkSpotsFrom]
  | succ k ih =>
    have hstep : nextFreeSpot occ (f 0) = p 0 := by
      let free := Finset.univ.filter (fun q : Fin m => f 0 ≤ q ∧ q ∉ occ)
      have hp : p 0 ∈ free := Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h 0).1, (h 0).2.1⟩
      rw [nextFreeSpot, dite_eq_left (show free.Nonempty from ⟨p 0, hp⟩)]
      refine le_antisymm (Finset.min'_le _ _ hp) (le_of_not_gt fun hlt => ?_)
      have hmin := (Finset.mem_filter.mp (Finset.min'_mem free ⟨p 0, hp⟩)).2
      obtain ho | ⟨j, hj, _⟩ := (h 0).2.2.2 _ hmin.1 hlt
      · exact hmin.2 ho
      · exact (Nat.not_lt_zero _) (Fin.lt_def.mp hj)
    simp only [List.ofFn_succ, parkSpotsFrom, hstep]
    congr 1
    apply ih
    intro i
    obtain ⟨hle, hocc, hfresh, hskip⟩ := h i.succ
    refine ⟨hle, ?_, fun j hj => hfresh j.succ (Fin.succ_lt_succ_iff.mpr hj), ?_⟩
    · exact fun hi => (Finset.mem_insert.mp hi).elim
        (fun he => hfresh 0 (Fin.lt_def.mpr (Nat.succ_pos _)) he.symm) hocc
    · intro q hq hlt
      obtain ho | ⟨j, hj, he⟩ := hskip q hq hlt
      · exact Or.inl (Finset.mem_insert_of_mem ho)
      · revert hj he
        refine Fin.cases (fun _ he => Or.inl (he ▸ Finset.mem_insert_self _ _)) ?_ j
        exact fun j hj he => Or.inr ⟨j, Fin.succ_lt_succ_iff.mp hj, he⟩

/-- **Lucky set from a certified parking assignment.** A zero-based assignment `p` determines
which cars park in their one-based preferred spots. It suffices to verify that each assigned spot
is at or above the zero-based preference, that no earlier car uses it, and that earlier cars
occupy every intervening spot. If the word is a Stirling permutation, the computed set is also
admissible at its order. -/
public theorem stirlingLuckySet_of_greedy_assignment {n : ℕ} {w : Fin (2 * n) → ℕ}
    (hw : IsStirlingPermutation n w) (p : Fin (2 * n) → Fin (2 * n)) (S : Finset ℕ)
    (h : ∀ i, (w i - 1) % (2 * n) ≤ (p i).val ∧ (∀ j < i, p j ≠ p i) ∧
      ∀ q : Fin (2 * n), (w i - 1) % (2 * n) ≤ q.val → q < p i → ∃ j < i, p j = q)
    (hS : (Finset.univ.filter fun i => (p i).val + 1 = w i).image (fun i => i.val + 1) = S) :
    stirlingLuckySet w = S ∧ IsAdmissibleLuckySet n S := by
  have hlist := parkSpotsFrom_eq_of_greedy (stirlingPref w) p ∅ fun i =>
    ⟨(h i).1, Finset.notMem_empty _, (h i).2.1, fun q hq hlt => Or.inr ((h i).2.2 q hq hlt)⟩
  have hpark (i : Fin (2 * n)) : parkSpots (stirlingPref w) i = p i := by
    rw [parkSpots, hlist, List.getD_eq_getElem _ _ (by simpa only [List.length_ofFn] using i.isLt),
      List.getElem_ofFn]
  have he : stirlingLuckySet w = S := by
    simpa only [stirlingLuckySet, stirlingParkSpot, hpark] using hS
  exact ⟨he, ⟨w, hw, he⟩⟩

end MetaMathlibExt

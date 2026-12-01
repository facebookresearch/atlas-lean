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
# The first run of unlucky cars in a Stirling permutation

Before the second lucky car, each displaced car extends the block of occupied spots by one.
This is Lemma 25 of Colmenarejo et al., *On the Lucky and Displacement Statistics of Stirling
Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7, p. 12.
-/

namespace MetaMathlibExt

open MathlibExt.Combinatorics.Enumerative.LuckyCarsWanted

-- A displaced car must prefer a spot inside the block. The fallback would not displace it.
private theorem nextFreeSpot_at_end {m lo stop : ℕ} {occ : Finset (Fin m)} {a : Fin m}
    (block : ∀ s : Fin m, s ∈ occ ↔ lo ≤ s.val ∧ s.val < stop)
    (moved : nextFreeSpot occ a ≠ a) : (nextFreeSpot occ a).val = stop := by
  have ha := (block a).mp (not_not.mp fun h => moved (nextFreeSpot_of_notMem h))
  unfold nextFreeSpot at moved ⊢
  split at moved
  · rename_i free
    rw [dite_eq_left free]
    let s := (Finset.univ.filter (fun q : Fin m => a ≤ q ∧ q ∉ occ)).min' free
    have hs := (Finset.mem_filter.mp (Finset.min'_mem _ free)).2
    change a.val ≤ s.val ∧ s ∉ occ at hs
    have lower : stop ≤ s.val := by
      by_contra! h
      exact hs.2 ((block s).mpr ⟨ha.1.trans hs.1, h⟩)
    let b : Fin m := ⟨stop, lower.trans_lt s.isLt⟩
    have hb : b ∉ occ := fun h => (Nat.lt_irrefl stop) ((block b).mp h).2
    have hab : a ≤ b := ha.2.le
    exact le_antisymm (Finset.min'_le _ b
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab, hb⟩)) lower
  · exact (moved rfl).elim

-- Read the actual parking list up to index k. A lucky car is allowed if it too parks at
-- the current right endpoint (in the application, only the very first car can be lucky).
private theorem spot_of_block_run {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m))
    (lo stop k : ℕ) (d : Fin m) (hk : k < l.length) (hle : lo ≤ stop)
    (block : ∀ s : Fin m, s ∈ occ ↔ lo ≤ s.val ∧ s.val < stop)
    (lucky : ∀ j, j ≤ k → (parkSpotsFrom l occ).getD j d = l.getD j d →
      (l.getD j d).val = stop + j) :
    ((parkSpotsFrom l occ).getD k d).val = stop + k := by
  induction l generalizing occ stop k with
  | nil => simp at hk
  | cons a l ih =>
    have head : (nextFreeSpot occ a).val = stop := by
      by_cases he : nextFreeSpot occ a = a
      · rw [he]
        simpa using lucky 0 (Nat.zero_le _) he
      · exact nextFreeSpot_at_end block he
    cases k with
    | zero => simpa [parkSpotsFrom] using head
    | succ k =>
      rw [parkSpotsFrom, List.getD_cons_succ, show stop + (k + 1) = stop + 1 + k by omega]
      apply ih _ (stop + 1) k (by simpa using hk) (by omega)
      · intro s
        rw [Finset.mem_insert, block, Fin.ext_iff, head]
        omega
      · intro j hj he
        have h := lucky (j + 1) (Nat.succ_le_succ hj) he
        exact h.trans (by omega)

private theorem length_parked {m : ℕ} (l : List (Fin m)) (occ : Finset (Fin m)) :
    (parkSpotsFrom l occ).length = l.length := by
  induction l generalizing occ with
  | nil => rfl
  | cons a l ih => simp [parkSpotsFrom, ih]

private theorem first_run {m : ℕ} (f : Fin m → Fin m) (i : Fin m)
    (onlyFirst : ∀ j ≤ i, parkSpots f j = f j → j.val = 0) :
    (parkSpots f i).val = (f ⟨0, i.pos⟩).val + i.val := by
  let lo := (f ⟨0, i.pos⟩).val
  apply spot_of_block_run (List.ofFn f) ∅ lo lo i.val i (by simp) le_rfl
  · simp
  · intro k hk he
    let j : Fin m := ⟨k, hk.trans_lt i.isLt⟩
    have hin : k < (List.ofFn f).length := by simpa only [List.length_ofFn] using hk.trans_lt i.isLt
    have hout : k < (parkSpotsFrom (List.ofFn f) ∅).length := (length_parked ..).symm ▸ hin
    rw [List.getD_eq_getElem _ _ hin, List.getElem_ofFn] at he ⊢
    rw [List.getD_eq_getElem _ _ hout] at he
    have parked : parkSpots f j = f j := (List.getD_eq_getElem _ _ hout).trans he
    obtain rfl : k = 0 := onlyFirst j hk parked
    rfl

/-- **Parking before the second lucky car.** Let $w = w_1 \cdots w_{2n}$ be a Stirling permutation
of order $n$, read as a parking function of length $2n$, and let $x$ be a lucky car of $w$ such
that exactly one lucky car of $w$ is smaller than $x$, so that $x$ is the second-smallest element
of the lucky set $\mathrm{Lucky}(w)$. Then every car $c$ with $2 \le c \le x - 1$ parks in spot
$w_1 + c - 1$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 3.5 (`jis-2024-24.6.7-lem-25`). -/
public theorem stirlingParkSpot_before_second_lucky (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (x : ℕ) (hx : x ∈ stirlingLuckySet w)
    (hx2 : ((stirlingLuckySet w).filter (· < x)).card = 1) (i : Fin (2 * n))
    (hi : 2 ≤ i.val + 1) (hix : i.val + 1 ≤ x - 1) :
    stirlingParkSpot w i = w ⟨0, i.pos⟩ + i.val := by
  obtain ⟨second, _, rfl⟩ := Finset.mem_image.mp hx
  have pref (j : Fin (2 * n)) : (stirlingPref w j).val + 1 = w j := by
    obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp (hw.1 j)
    simp only [stirlingPref, Nat.mod_eq_of_lt (show w j - 1 < 2 * n by omega)]
    omega
  have first := (stirlingLuckySet_basic n (by have := second.pos; omega) w hw).1
  have run := first_run (stirlingPref w) i (by
    intro j hj he
    have lucky : j.val + 1 ∈ stirlingLuckySet w :=
      Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        simpa only [stirlingParkSpot, he] using pref j⟩, rfl⟩
    have hj' := Fin.le_def.mp hj
    have unique := Finset.card_le_one.mp hx2.le (j.val + 1)
      (Finset.mem_filter.mpr ⟨lucky, by omega⟩) 1 (Finset.mem_filter.mpr ⟨first, by omega⟩)
    omega)
  rw [stirlingParkSpot, run, ← pref ⟨0, i.pos⟩]
  omega

end MetaMathlibExt

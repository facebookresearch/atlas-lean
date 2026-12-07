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

For a Stirling permutation of order $n$ with a second lucky car $x$, each car between the first
and the second lucky cars extends the block of occupied spots by one. If $w_1 = 1$, the occupied
block immediately before car $x$ arrives is $1, \dots, x-1$. Car $x$ must find its preferred spot
unoccupied, which gives $x \le w_x$; the Stirling alphabet gives $w_x \le n$.

If the second lucky car occurs at $x > n$, the earlier cars already occupy every spot from
$w_1$ through $n$. Its preference $w_x$ is below $w_1$ and below every earlier preference.
Such a new minimum in a Stirling permutation has an odd one-based position, so $x$ is odd.

## References

- Laura Colmenarejo, Aleyah Dawkins, Jennifer Elder, Pamela E. Harris, Kimberly J. Harry,
  Selvi Kara, Dorian Smith, and Bridget Eileen Tenner, *On the Lucky and Displacement Statistics
  of Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7, pp. 1–24,
  Lemma 25, Remark 26, Lemma 27, and Proposition 28 (p. 12); Lemma 29 (p. 13).
  https://cs.uwaterloo.ca/journals/JIS/VOL27/Tenner/tenner12.pdf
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

/-- **Preference of the second lucky car.** Let $w = w_1 \cdots w_{2n}$ be a Stirling permutation
of order $n$, read as a parking function of length $2n$, and let $x$ be a lucky car of $w$ such
that exactly one lucky car of $w$ is smaller than $x$, so that $x$ is the second-smallest element
of the lucky set $\mathrm{Lucky}(w)$. If $w_1 = 1$, then $x \le w_x \le n$.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Lemma 29 (p. 13) (`jis-2024-24.6.7-lem-29`). -/
public theorem stirling_second_lucky_pref (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (x : ℕ) (hx : x ∈ stirlingLuckySet w)
    (hx2 : ((stirlingLuckySet w).filter (· < x)).card = 1) (i : Fin (2 * n))
    (hi : i.val + 1 = x) (hw1 : w ⟨0, i.pos⟩ = 1) : x ≤ w i ∧ w i ≤ n := by
  obtain ⟨hpos, hmax⟩ := Finset.mem_Icc.mp (hw.letter_mem_Icc i)
  have hiLucky : stirlingParkSpot w i = w i :=
    mem_stirlingLuckySet_iff.mp (by simpa only [hi] using hx)
  refine ⟨le_of_not_gt fun hlt => ?_, hmax⟩
  let j : Fin (2 * n) := ⟨w i - 1, by have := i.isLt; omega⟩
  have hj : j.val + 1 = w i := by dsimp [j]; omega
  -- If the preferred spot is below x, the car with that number already occupies it.
  have hjSpot : stirlingParkSpot w j = w i := by
    by_cases h1 : w i = 1
    · have h0 : j = ⟨0, i.pos⟩ := Fin.ext (show j.val = 0 by omega)
      have hn : 1 ≤ n := by have := i.pos; omega
      have hfirst := (stirlingLuckySet_basic n hn w hw).1
      have hfirstSpot := (mem_stirlingLuckySet_iff (w := w) (i := ⟨0, i.pos⟩)).mp hfirst
      simpa only [h0, hw1, h1] using hfirstSpot
    · rw [stirlingParkSpot_before_second_lucky n w hw x hx hx2 j (by omega) (by omega), hw1]
      omega
  have he := ExtremelyLuckyDisplacement.spot_injective hw (hjSpot.trans hiLucky.symm)
  have := congrArg Fin.val he
  omega

/-- **A second lucky car beyond $n$ is odd.** Let $w = w_1 \cdots w_{2n}$ be a Stirling
permutation of order $n$, read as a parking function of length $2n$, and let $x$ be a lucky car
of $w$ such that exactly one lucky car of $w$ is smaller than $x$, so that $x$ is the
second-smallest element of the lucky set $\mathrm{Lucky}(w)$. If $x > n$, then $x$ is odd.

Source: L. Colmenarejo et al., *On the Lucky and Displacement Statistics of
Stirling Permutations*, Journal of Integer Sequences 27 (2024), Article 24.6.7,
Proposition 28 (p. 12) (`jis-2024-24.6.7-prop-28`). -/
public theorem stirling_second_lucky_odd (n : ℕ) (w : Fin (2 * n) → ℕ)
    (hw : IsStirlingPermutation n w) (x : ℕ) (hx : x ∈ stirlingLuckySet w)
    (hx2 : ((stirlingLuckySet w).filter (· < x)).card = 1) (hxn : n < x) : Odd x := by
  obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hx
  change j.val + 1 = x at hj
  let first : Fin (2 * n) := ⟨0, j.pos⟩
  have hjSpot : stirlingParkSpot w j = w j := mem_stirlingLuckySet_iff.mp (hj ▸ hx)
  have parked (i : Fin (2 * n)) (hi : i < j) : stirlingParkSpot w i = w first + i.val := by
    by_cases h : i.val = 0
    · have hiFirst : i = first := Fin.ext h
      have hfirst := (stirlingLuckySet_basic n (by have := j.pos; omega) w hw).1
      simpa only [hiFirst, first, Nat.add_zero] using
        (mem_stirlingLuckySet_iff (w := w) (i := first)).mp hfirst
    · exact stirlingParkSpot_before_second_lucky n w hw x hx hx2 i (by omega)
        (by have := Fin.lt_def.mp hi; omega)
  -- Every legal preference at or above the first spot is already occupied.
  have left : w j < w first := by
    by_contra! h
    let k : ℕ := w j - w first
    have hk : k < j.val := by
      have := (Finset.mem_Icc.mp (hw.letter_mem_Icc first)).1
      have := (Finset.mem_Icc.mp (hw.letter_mem_Icc j)).2
      dsimp [k]
      omega
    let i : Fin (2 * n) := ⟨k, hk.trans j.isLt⟩
    have hi : i < j := hk
    have he : stirlingParkSpot w i = stirlingParkSpot w j := by
      rw [parked i hi, hjSpot]
      exact Nat.add_sub_of_le h
    exact hi.ne (ExtremelyLuckyDisplacement.spot_injective hw he)
  -- An earlier car preferring at or below this still-free spot could not have passed it.
  rw [← hj]
  apply stirling_odd_of_lt_all_before n w hw j
  intro i hi
  by_contra! h
  have hle := ExtremelyLuckyDisplacement.spot_le_of_later hw hi (h.trans_eq hjSpot.symm)
  rw [parked i hi, hjSpot] at hle
  omega

end MetaMathlibExt

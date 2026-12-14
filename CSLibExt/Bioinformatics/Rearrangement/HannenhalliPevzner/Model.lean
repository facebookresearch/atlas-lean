/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevznerDefs
public import CSLibExt.Bioinformatics.Rearrangement.HannenhalliPevzner.Reflect

/-!
# The unsigned image of a signed permutation and its reversals

For a valid signed permutation `π` of `1..n`, the unsigned image `image n π` is a permutation of
the positions `0..2n+1`: `img n π p` is its value at the position `p`, and `pos n π v` the position
of the value `v`. A signed reversal of the entries `i..j` reflects the positions `2i+1..2j+2` of
the image (`img_srev`, `pos_srev`): the values stay, their positions move.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

open Cslib.Bioinformatics.Rearrangement.SortingByReversals
open WantedExt.Biology.ComputationalBiology.HannenhalliPevznerWanted

/-- The entries of a reversed block of a list: position `p` of `revBlock l i j` holds the entry at
the reflected position of `l`. -/
theorem revBlock_getElem? (l : List ℤ) (i j p : ℕ) (hij : i ≤ j) (hj : j < l.length) :
    (revBlock l i j)[p]? = l[rv i j p]? := by
  rw [revBlock_eq]
  unfold rv
  by_cases h1 : p < i
  · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp; omega),
      List.getElem?_take_of_lt h1]
    simp [show ¬ (i ≤ p) by omega]
  · by_cases h2 : p ≤ j
    · have hc : i ≤ p ∧ p ≤ j := ⟨by omega, h2⟩
      simp only [hc, and_self, ↓reduceIte]
      rw [List.getElem?_append_left (by simp; omega),
        List.getElem?_append_right (by simp; omega)]
      simp only [List.length_take]
      rw [List.getElem?_reverse (by simp; omega)]
      simp only [List.length_take, List.length_drop, List.getElem?_take, List.getElem?_drop]
      have e1 : min (j + 1 - i) (l.length - i) = j + 1 - i := by omega
      rw [e1, show min i l.length = i by omega]
      simp only [show j + 1 - i - 1 - (p - i) < j + 1 - i by omega, ↓reduceIte]
      rw [show i + (j + 1 - i - 1 - (p - i)) = i + j - p by omega]
    · have hc : ¬ (i ≤ p ∧ p ≤ j) := fun h => h2 h.2
      simp only [hc, ↓reduceIte]
      rw [List.getElem?_append_right (by simp; omega)]
      simp only [List.length_append, List.length_take, List.length_reverse, List.length_drop]
      rw [show min i l.length + min (j + 1 - i) (l.length - i) = j + 1 by omega]
      rw [List.getElem?_drop]
      congr 1
      omega

/-- The unsigned image of a valid signed permutation is a permutation of `0..2n+1`. -/
theorem image_perm {n : ℕ} {π : List ℤ} (h : SValid n π) :
    (image n π).Perm (List.range (2 * n + 2)) := by
  have hd := dbl_valid h
  unfold UValid at hd
  have h1 : (0 :: dbl π ++ [((2 * n + 1 : ℕ) : ℤ)]).Perm
      (0 :: List.map Int.ofNat (List.Icc 1 (2 * n)) ++ [((2 * n + 1 : ℕ) : ℤ)]) :=
    (List.Perm.cons 0 hd).append_right _
  have h2 := h1.map Int.toNat
  unfold image
  refine h2.trans ?_
  have : List.map Int.toNat (0 :: List.map Int.ofNat (List.Icc 1 (2 * n)) ++
      [((2 * n + 1 : ℕ) : ℤ)]) = List.range (2 * n + 2) := by
    simp only [List.map_append, List.map_cons, List.map_map]
    unfold List.Icc
    rw [List.range_succ, List.range_eq_range']
    rw [List.range'_succ]
    simp [Function.comp_def]
    omega
  rw [this]

/-- The doubling of a valid signed permutation has `2n` entries. -/
theorem dbl_length {n : ℕ} {π : List ℤ} (h : SValid n π) : (dbl π).length = 2 * n := by
  have hd := dbl_valid h
  unfold UValid at hd
  have := hd.length_eq
  simpa [List.Icc] using this

/-- The unsigned image has `2n+2` entries. -/
theorem image_length {n : ℕ} {π : List ℤ} (h : SValid n π) : (image n π).length = 2 * n + 2 := by
  simpa using (image_perm h).length_eq

/-- The entries of the unsigned image are distinct. -/
theorem image_nodup {n : ℕ} {π : List ℤ} (h : SValid n π) : (image n π).Nodup :=
  (image_perm h).nodup_iff.mpr (List.nodup_range)

/-- Every value below `2n+2` occurs in the unsigned image. -/
theorem mem_image {n : ℕ} {π : List ℤ} (h : SValid n π) {v : ℕ} (hv : v < 2 * n + 2) :
    v ∈ image n π := by
  rw [(image_perm h).mem_iff]
  exact List.mem_range.mpr hv

/-- The entries after the first of the framed list. -/
theorem frame_getElem? (L : List ℤ) (x : ℤ) (q : ℕ) :
    (0 :: (L ++ [x]))[q + 1]? =
      if q < L.length then L[q]? else if q = L.length then some x else none := by
  rw [List.getElem?_cons_succ]
  by_cases h : q < L.length
  · rw [List.getElem?_append_left h]
    simp [h]
  · rw [List.getElem?_append_right (by omega)]
    by_cases h2 : q = L.length
    · subst h2; simp
    · simp only [h, h2, ↓reduceIte]
      simp
      omega

/-- The entries of the unsigned image after the first one. -/
theorem image_getElem?_succ {n : ℕ} {π : List ℤ} (h : SValid n π) (q : ℕ) :
    (image n π)[q + 1]? = (if q < 2 * n then (dbl π)[q]? else if q = 2 * n then
      some ((2 * n + 1 : ℕ) : ℤ) else none).map Int.toNat := by
  unfold image
  rw [List.getElem?_map]
  have : (0 :: dbl π ++ [((2 * n + 1 : ℕ) : ℤ)]) = 0 :: (dbl π ++ [((2 * n + 1 : ℕ) : ℤ)]) := rfl
  rw [this, frame_getElem?, dbl_length h]

/-- The first entry of the unsigned image is `0`. -/
theorem image_getElem?_zero (n : ℕ) (π : List ℤ) : (image n π)[0]? = some 0 := by
  unfold image
  simp

/-- A reversal of the entries `i..j` of a signed permutation reflects the positions
`2i+1..2j+2` of its unsigned image. -/
theorem image_srev_getElem? {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j)
    (hj : j < n) (p : ℕ) :
    (image n (srevBlock π i j))[p]? = (image n π)[rv (2 * i + 1) (2 * j + 2) p]? := by
  have hv := srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)
  have hdl := dbl_srevBlock n π i j h hij (by rw [SValid_length n π h]; exact hj)
  rcases p with _ | q
  · rw [image_getElem?_zero]
    have : rv (2 * i + 1) (2 * j + 2) 0 = 0 := by unfold rv; split_ifs <;> omega
    rw [this, image_getElem?_zero]
  · have e1 : rv (2 * i + 1) (2 * j + 2) (q + 1) = rv (2 * i) (2 * j + 1) q + 1 := by
      unfold rv; split_ifs <;> omega
    rw [e1, image_getElem?_succ hv, image_getElem?_succ h, hdl]
    have e2 : (rv (2 * i) (2 * j + 1) q < 2 * n) ↔ (q < 2 * n) := by
      unfold rv; split_ifs <;> omega
    have e3 : (rv (2 * i) (2 * j + 1) q = 2 * n) ↔ (q = 2 * n) := by
      unfold rv; split_ifs <;> omega
    rw [if_congr e2 rfl rfl, if_congr e3 rfl rfl]
    by_cases hq : q < 2 * n
    · simp only [hq, ↓reduceIte]
      rw [revBlock_getElem? _ _ _ _ (by omega) (by rw [dbl_length h]; omega)]
    · simp only [hq, ↓reduceIte]

/-- The value of the unsigned image at a position (`0` past the end). -/
def img (n : ℕ) (π : List ℤ) (p : ℕ) : ℕ := (image n π).getD p 0

/-- A reversal reflects the positions of the values. -/
theorem img_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
    (p : ℕ) : img n (srevBlock π i j) p = img n π (rv (2 * i + 1) (2 * j + 2) p) := by
  unfold img
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    image_srev_getElem? h i j hij hj]

/-- Positions below `2n+2` hold values below `2n+2`. -/
theorem img_lt {n : ℕ} {π : List ℤ} (h : SValid n π) {p : ℕ} (hp : p < 2 * n + 2) :
    img n π p < 2 * n + 2 := by
  unfold img
  have hl := image_length h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  have := (image_perm h).subset (List.getElem_mem (by omega : p < (image n π).length))
  exact List.mem_range.mp this

/-- The position of a value in the unsigned image. -/
theorem pos_img {n : ℕ} {π : List ℤ} (h : SValid n π) {p : ℕ} (hp : p < 2 * n + 2) :
    pos n π (img n π p) = p := by
  unfold pos img
  have hl := image_length h
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  simp only [Option.getD_some]
  exact (image_nodup h).idxOf_getElem p (by omega)

/-- The value at the position of a value is the value. -/
theorem img_pos {n : ℕ} {π : List ℤ} (h : SValid n π) {v : ℕ} (hv : v < 2 * n + 2) :
    img n π (pos n π v) = v := by
  unfold pos img
  have hm := mem_image h hv
  have hlt : (image n π).idxOf v < (image n π).length := List.idxOf_lt_length_iff.mpr hm
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]
  simp

/-- Values below `2n+2` sit at positions below `2n+2`. -/
theorem pos_lt {n : ℕ} {π : List ℤ} (h : SValid n π) {v : ℕ} (hv : v < 2 * n + 2) :
    pos n π v < 2 * n + 2 := by
  unfold pos
  have hm := mem_image h hv
  have := List.idxOf_lt_length_iff.mpr hm
  rwa [image_length h] at this

/-- A reversal of the entries `i..j` reflects the positions `2i+1..2j+2` of the values. -/
theorem pos_srev {n : ℕ} {π : List ℤ} (h : SValid n π) (i j : ℕ) (hij : i ≤ j) (hj : j < n)
    {v : ℕ} (hv : v < 2 * n + 2) :
    pos n (srevBlock π i j) v = rv (2 * i + 1) (2 * j + 2) (pos n π v) := by
  have hv' := srevBlock_valid n π i j h hij (by rw [SValid_length n π h]; exact hj)
  have hp := pos_lt h hv
  have key : img n (srevBlock π i j) (rv (2 * i + 1) (2 * j + 2) (pos n π v)) = v := by
    rw [img_srev h i j hij hj, rv_rv, img_pos h hv]
  have hr : rv (2 * i + 1) (2 * j + 2) (pos n π v) < 2 * n + 2 := rv_lt (by omega) hp
  have := pos_img hv' hr
  rw [key] at this
  exact this

end Cslib.Bioinformatics.Rearrangement.HannenhalliPevzner

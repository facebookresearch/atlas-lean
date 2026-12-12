/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

open Finset

namespace MetaMathlibExt
namespace OddStepHarmonicBlock

private noncomputable def peak (a d L : ℕ) : ℕ :=
  (range L).sup fun j => multiplicity 2 (a + j * d)

private def blockSum (a d L r : ℕ) (c : ℕ → ℤ) : ℚ :=
  ∑ j ∈ range L, (c j : ℚ) / ((a + j * d : ℕ) : ℚ) ^ r

private lemma dvd_iff {k n : ℕ} (hn : 0 < n) :
    2 ^ k ∣ n ↔ k ≤ multiplicity 2 n :=
  Nat.pow_dvd_iff_le_multiplicity (by decide) hn.ne'

private lemma no_tie {a d L i j m : ℕ} (ha : 0 < a) (hd : Odd d)
    (hij : i < j) (hj : j < L) (hmax : ∀ t < L, multiplicity 2 (a + t * d) ≤ m)
    (hi : multiplicity 2 (a + i * d) = m) (hj' : multiplicity 2 (a + j * d) = m) : False := by
  let b := 2 ^ m
  have hb : 0 < b := pow_pos (by decide) _
  have di : b ∣ a + i * d := (dvd_iff (by omega)).2 hi.ge
  have dj : b ∣ a + j * d := (dvd_iff (by omega)).2 hj'.ge
  have dd : b ∣ (j - i) * d := by
    rw [Nat.sub_mul]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub dj di
  have hstep : b ∣ j - i := (hd.coprime_two_left.pow_left m).dvd_of_dvd_mul_right dd
  have gap := Nat.le_of_dvd (by omega : 0 < j - i) hstep
  obtain ⟨u, hu⟩ := di
  have huodd : Odd u := by
    by_contra h
    obtain ⟨w, hw⟩ := Nat.not_odd_iff_even.mp h
    have hdiv : 2 ^ (m + 1) ∣ a + i * d := ⟨w, by rw [hu, hw, pow_succ]; dsimp [b]; ring⟩
    have := (dvd_iff (by omega)).1 hdiv
    omega
  obtain ⟨v, hv⟩ := huodd.add_odd hd
  have ht : 2 ^ (m + 1) ∣ a + (i + b) * d := by
    refine ⟨v, ?_⟩
    calc
      a + (i + b) * d = a + i * d + b * d := by ring
      _ = b * (u + d) := by rw [hu]; ring
      _ = 2 ^ (m + 1) * v := by rw [hv, pow_succ]; dsimp [b]; ring
  have h₁ := (dvd_iff (by omega)).1 ht
  have h₂ := hmax (i + b) (by omega)
  omega

private lemma unique_peak {a d L : ℕ} (ha : 0 < a) (hd : Odd d) (hL : 0 < L) :
    ∃ i < L, multiplicity 2 (a + i * d) = peak a d L ∧
      ∀ j < L, j ≠ i → multiplicity 2 (a + j * d) < peak a d L := by
  classical
  have hm (t) (ht : t < L) : multiplicity 2 (a + t * d) ≤ peak a d L :=
    le_sup (f := fun t => multiplicity 2 (a + t * d)) (mem_range.mpr ht)
  obtain ⟨i, hi, H⟩ := exists_max_image (range L) (fun t => multiplicity 2 (a + t * d))
    ⟨0, mem_range.mpr hL⟩
  have he : multiplicity 2 (a + i * d) = peak a d L :=
    le_antisymm (hm _ (mem_range.mp hi)) (Finset.sup_le H)
  refine ⟨i, mem_range.mp hi, he, fun j hj hne => (hm j hj).lt_of_ne ?_⟩
  intro h
  rcases lt_or_gt_of_ne hne with hji | hij
  · exact no_tie ha hd hji (mem_range.mp hi) hm h he
  · exact no_tie ha hd hij hj hm he h

private lemma sum_higher {s : Finset ℕ} {f : ℕ → ℚ} {x : ℚ}
    (h : ∀ i ∈ s, padicValRat 2 x < padicValRat 2 (f i)) :
    (∑ i ∈ s, f i) = 0 ∨ padicValRat 2 x < padicValRat 2 (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi]
    by_cases hz : f i + ∑ j ∈ s, f j = 0
    · exact Or.inl hz
    right
    have h₁ := h i (mem_insert_self ..)
    rcases ih (fun j hj => h j (mem_insert_of_mem hj)) with h₂ | h₂
    · simpa [h₂] using h₁
    · exact padicValRat.lt_add_of_lt hz h₁ h₂

private lemma denominator_of_val {x : ℚ} {b : ℕ} (h : padicValRat 2 x = -(b : ℤ)) :
    multiplicity 2 x.den = b := by
  have hc := x.reduced
  rw [padicValRat_def, padicValInt] at h
  by_cases hn : 2 ∣ x.num.natAbs
  · have hd : ¬ 2 ∣ x.den := fun h' => Nat.not_coprime_of_dvd_of_dvd (by decide) hn h' hc
    rw [multiplicity_eq_zero_of_not_dvd hd] at h ⊢
    omega
  · rw [multiplicity_eq_zero_of_not_dvd hn] at h
    omega

private lemma block_den {a d L r : ℕ} (ha : 0 < a) (hd : Odd d) (hL : 0 < L)
    (hr : 0 < r) (c : ℕ → ℤ) (hc : ∀ j < L, Odd (c j)) :
    blockSum a d L r c ≠ 0 ∧ multiplicity 2 (blockSum a d L r c).den = r * peak a d L := by
  classical
  let f (j : ℕ) := (c j : ℚ) / ((a + j * d : ℕ) : ℚ) ^ r
  have hcn (j) (hj : j < L) : c j ≠ 0 := by obtain ⟨v,h⟩ := hc j hj; omega
  have hf (j) (hj : j < L) : f j ≠ 0 := by
    exact div_ne_zero (Int.cast_ne_zero.mpr (hcn j hj)) (pow_ne_zero _ (by positivity))
  have hv (j) (hj : j < L) : padicValRat 2 (f j) = -(r * multiplicity 2 (a + j * d) : ℕ) := by
    dsimp only [f]
    rw [padicValRat.div (Int.cast_ne_zero.mpr (hcn j hj))
      (pow_ne_zero _ (by positivity)), padicValRat.of_int, padicValInt.eq_zero_of_not_dvd,
      padicValRat.pow, padicValRat.of_nat]
    · push_cast; ring
    · intro h
      obtain ⟨z,hz⟩ := hc j hj
      obtain ⟨w,hw⟩ := h
      omega
  obtain ⟨i, hi, he, hlt⟩ := unique_peak ha hd hL
  let rest := ∑ j ∈ (range L).erase i, f j
  have hrest : rest = 0 ∨ padicValRat 2 (f i) < padicValRat 2 rest := by
    apply sum_higher
    intro j hj
    obtain ⟨hne,hj⟩ := mem_erase.mp hj
    have h := Nat.mul_lt_mul_of_pos_left (hlt j (mem_range.mp hj) hne) hr
    rw [hv _ hi, hv _ (mem_range.mp hj), he]
    exact neg_lt_neg (by exact_mod_cast h)
  have hs : blockSum a d L r c = f i + rest :=
    (add_sum_erase (range L) f (mem_range.mpr hi)).symm
  have hn : f i + rest ≠ 0 := by
    intro h
    have heq : f i = -rest := by linarith
    rcases hrest with hz | hl
    · exact hf i hi (by simpa [hz] using heq)
    · rw [heq, padicValRat.neg] at hl
      exact (lt_irrefl _ hl)
  refine ⟨hs ▸ hn, denominator_of_val ?_⟩
  rw [hs]
  have hx : padicValRat 2 (f i + rest) = padicValRat 2 (f i) := by
    rcases hrest with hz | hl
    · simp [hz]
    · by_cases hz : rest = 0
      · simp [hz]
      · rw [padicValRat.add_eq_min hn (hf i hi) hz hl.ne, min_eq_left hl.le]
  rw [hx, hv i hi, he]


private lemma cast_range_card (L q : ℕ) [NeZero q] :
    ((range L).image (fun j : ℕ => (j : ZMod q))).card = min L q := by
  classical
  by_cases h : L ≤ q
  · rw [min_eq_left h, card_image_of_injOn, card_range]
    intro i hi j hj hij
    have he := congrArg ZMod.val hij
    rwa [ZMod.val_natCast_of_lt ((mem_range.mp hi).trans_le h),
      ZMod.val_natCast_of_lt ((mem_range.mp hj).trans_le h)] at he
  · have he : (range L).image (fun j : ℕ => (j : ZMod q)) = univ := by
      apply eq_univ_of_forall
      intro x
      exact mem_image.mpr ⟨x.val, mem_range.mpr (by have := x.val_lt; omega), x.natCast_zmod_val⟩
    rw [he, card_univ, ZMod.card, min_eq_right (by omega)]

private lemma start_count {d L r k : ℕ} (hd : Odd d) (hL : 0 < L) (hr : 0 < r)
    (c : ℕ → ℤ) (hc : ∀ j < L, Odd (c j)) :
    (univ.filter fun x : ZMod (2 ^ k) =>
      multiplicity 2 (blockSum (x.val + 1) d L r c).den < r * k).card = 2 ^ k - L := by
  classical
  let q := 2 ^ k
  let T : Finset (ZMod q) := (range L).image fun j : ℕ => (j : ZMod q)
  let g : ZMod q → ZMod q := fun t => -(1 + t * d)
  have hd' : IsUnit (d : ZMod q) :=
    (ZMod.isUnit_iff_coprime _ _).mpr (hd.coprime_two_right.pow_right k)
  have hg : Function.Injective g := by
    intro x y h
    exact hd'.mul_left_inj.mp (add_left_cancel (neg_injective h))
  have hsize : (T.image g).card = min L q := by rw [card_image_of_injective _ hg, cast_range_card]
  have he (x : ZMod q) :
      multiplicity 2 (blockSum (x.val + 1) d L r c).den < r * k ↔ x ∉ T.image g := by
    rw [(block_den (Nat.succ_pos _) hd hL hr c hc).2, Nat.mul_lt_mul_left hr]
    have hbad : k ≤ peak (x.val + 1) d L ↔ x ∈ T.image g := by
      have hm : k ≤ peak (x.val + 1) d L ↔ ∃ j < L, q ∣ (x.val + 1 + j * d) := by
        constructor
        · intro h
          obtain ⟨j,hj,hv,_⟩ := unique_peak (Nat.succ_pos x.val) hd hL
          exact ⟨j,hj,(dvd_iff (by omega)).2 (hv ▸ h)⟩
        · rintro ⟨j,hj,hdiv⟩
          exact ((dvd_iff (by omega)).1 hdiv).trans
            (le_sup (f := fun j => multiplicity 2 (x.val + 1 + j * d)) (mem_range.mpr hj))
      rw [hm]
      constructor
      · rintro ⟨j,hj,hdiv⟩
        have hzero := (ZMod.natCast_eq_zero_iff _ _).2 hdiv
        push_cast at hzero
        rw [ZMod.natCast_zmod_val] at hzero
        refine mem_image.mpr ⟨j, mem_image.mpr ⟨j, mem_range.mpr hj, rfl⟩, ?_⟩
        dsimp [g]
        linear_combination -hzero
      · intro h
        obtain ⟨t,ht,rfl⟩ := mem_image.mp h
        obtain ⟨j,hj,rfl⟩ := mem_image.mp ht
        refine ⟨j,mem_range.mp hj,(ZMod.natCast_eq_zero_iff _ _).1 ?_⟩
        push_cast
        rw [ZMod.natCast_zmod_val]
        dsimp [g]
        ring
    exact lt_iff_not_ge.trans (not_congr hbad)
  have heq : (univ.filter fun x : ZMod q =>
      multiplicity 2 (blockSum (x.val + 1) d L r c).den < r * k) = univ \ T.image g := by
    ext x
    simp [he]
  rw [heq, card_sdiff_of_subset (subset_univ _), card_univ, ZMod.card, hsize]
  omega

end OddStepHarmonicBlock

open OddStepHarmonicBlock in
/-- **Dyadic denominators of odd-step harmonic blocks.**
Assume the start and length are positive, the step is positive and odd, the common power is
positive, and all numerators are odd integers of either sign. The sum of those weighted reciprocal
powers is nonzero. Its reduced denominator contains exactly the power of two obtained by taking
the largest dyadic valuation among the terms' original denominators and multiplying by the common
power. For a nonnegative integer k, among all starts from one through 2ᵏ exactly max(2ᵏ−length,0)
have denominator valuation below k times the common power.

Source: Pete L. Clark, *Number Theory: A Contemporary Introduction* (2018),
[Chapter 1 §4.1, pp. 19–20](http://alpha.math.uga.edu/~pete/4400FULL2018.pdf#page=20).
The valuation of the ordinary harmonic prefix is posed as an exercise. The weighted progression
and distribution over its starts are derived here. -/
public theorem dyadic_denominators_of_odd_step_harmonic_blocks
    {a d L r k : ℕ} (ha : 0 < a) (hd : Odd d) (hL : 0 < L) (hr : 0 < r)
    (c : ℕ → ℤ) (hc : ∀ j < L, Odd (c j)) :
    let S (b : ℕ) := ∑ j ∈ range L, (c j : ℚ) / ((b + j * d : ℕ) : ℚ) ^ r
    S a ≠ 0 ∧ multiplicity 2 (S a).den = r * (range L).sup (fun j => multiplicity 2 (a + j * d)) ∧
      (univ.filter fun x : ZMod (2 ^ k) => multiplicity 2 (S (x.val + 1)).den < r * k).card =
        2 ^ k - L :=
  ⟨(block_den ha hd hL hr c hc).1, (block_den ha hd hL hr c hc).2, start_count hd hL hr c hc⟩

end MetaMathlibExt

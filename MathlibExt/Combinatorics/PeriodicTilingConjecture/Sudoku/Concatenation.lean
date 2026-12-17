/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.PseudoAffine

/-!
# The concatenation lemma

Lemma 9.3 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): a function on the `8 × 8` square `{0, …, 7}²` with values in `ℤ/qℤ`,
`q = 2^s`, that is affine along every horizontal line, diagonal and anti-diagonal agrees on the
square with a pseudo-affine function. The proof is the paper's elimination.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

variable {s : ℕ}

/-- A function on `ℤ²` is affine on the square `{0, …, 7}²` along every line of slope
`j ∈ {-1, 0, 1}`: the hypothesis of Lemma 9.3. -/
def LineAffineOnSquare (G : ℤ → ℤ → ZMod (2 ^ s)) : Prop :=
  ∀ j : ℤ, (j = -1 ∨ j = 0 ∨ j = 1) → ∀ i : ℤ, ∃ α β : ZMod (2 ^ s), ∀ n : ℤ, 0 ≤ n → n ≤ 7 →
    0 ≤ j * n + i → j * n + i ≤ 7 → G n (j * n + i) = α * n + β

/-- The difference of two functions affine along lines on the square is affine along lines. -/
theorem LineAffineOnSquare.sub {G H : ℤ → ℤ → ZMod (2 ^ s)} (hG : LineAffineOnSquare G)
    (hH : LineAffineOnSquare H) : LineAffineOnSquare (fun n m => G n m - H n m) := by
  intro j hj i
  obtain ⟨α, β, h⟩ := hG j hj i
  obtain ⟨α', β', h'⟩ := hH j hj i
  exact ⟨α - α', β - β', fun n h1 h2 h3 h4 => by
    change G n (j * n + i) - H n (j * n + i) = _
    rw [h n h1 h2 h3 h4, h' n h1 h2 h3 h4]; ring⟩

/-- A pseudo-affine function is affine along lines on the square. -/
theorem lineAffineOnSquare_pseudoAffine (hs : 2 ≤ s) (A B C D : ℤ) :
    LineAffineOnSquare (pseudoAffine s A B C D) := by
  intro j _ i
  obtain ⟨α, β, h⟩ := pseudoAffine_line hs A B C D j i
  exact ⟨α, β, fun n _ _ _ _ => h n⟩

/-- An affine function vanishing at two points at odd distance vanishes identically. -/
theorem affine_eq_zero_of_odd {α β : ZMod (2 ^ s)} {a b : ℤ} (hab : Odd (b - a))
    (ha : α * a + β = 0) (hb : α * b + β = 0) : α = 0 ∧ β = 0 := by
  have h1 : ((b - a : ℤ) : ZMod (2 ^ s)) * α = 0 := by push_cast; linear_combination hb - ha
  have hα := eq_zero_of_odd_mul_eq_zero hab h1
  refine ⟨hα, ?_⟩
  rw [hα, zero_mul, zero_add] at ha
  exact ha

/-- A function affine on a line segment of the square that vanishes at two points of the segment
at odd distance vanishes on the whole segment. -/
theorem LineAffineOnSquare.eq_zero_of_two {H : ℤ → ℤ → ZMod (2 ^ s)} (hH : LineAffineOnSquare H)
    {j : ℤ} (hj : j = -1 ∨ j = 0 ∨ j = 1) (i a b : ℤ) (ha : 0 ≤ a ∧ a ≤ 7 ∧ 0 ≤ j * a + i ∧
      j * a + i ≤ 7) (hb : 0 ≤ b ∧ b ≤ 7 ∧ 0 ≤ j * b + i ∧ j * b + i ≤ 7) (hab : Odd (b - a))
    (h1 : H a (j * a + i) = 0) (h2 : H b (j * b + i) = 0) :
    ∀ n : ℤ, 0 ≤ n → n ≤ 7 → 0 ≤ j * n + i → j * n + i ≤ 7 → H n (j * n + i) = 0 := by
  obtain ⟨α, β, h⟩ := hH j hj i
  rw [h a ha.1 ha.2.1 ha.2.2.1 ha.2.2.2] at h1
  rw [h b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2] at h2
  obtain ⟨rfl, rfl⟩ := affine_eq_zero_of_odd hab h1 h2
  intro n h3 h4 h5 h6
  rw [h n h3 h4 h5 h6]; ring

/-- The first elimination step of Lemma 9.3: if `H` is affine along lines on the square and
vanishes on the bottom row and the main diagonal, then on the row `m = 1` it is
`α (n - 1)` with `4 α = 0`. -/
theorem LineAffineOnSquare.row_one {H : ℤ → ℤ → ZMod (2 ^ s)} (hH : LineAffineOnSquare H)
    (h0 : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n 0 = 0) (hd : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n n = 0) :
    ∃ α : ZMod (2 ^ s), 4 * α = 0 ∧ ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n 1 = α * (n - 1) := by
  -- the anti-diagonal `n + m = 6` vanishes, as it vanishes at `(3, 3)` and `(6, 0)`
  have h51 : H 5 1 = 0 := by
    have := hH.eq_zero_of_two (j := -1) (by norm_num) 6 3 6 (by norm_num) (by norm_num)
      (by decide) (by norm_num [hd 3]) (by norm_num [h0 6])
    simpa using this 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨α, β, h⟩ := hH 0 (by norm_num) 1
  simp only [zero_mul, zero_add] at h
  have e1 := h 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have e5 := h 5 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  rw [hd 1 (by norm_num) (by norm_num)] at e1
  rw [h51] at e5
  push_cast at e1 e5
  refine ⟨α, by linear_combination e1 - e5, fun n h1 h2 => ?_⟩
  rw [h n h1 h2 (by norm_num) (by norm_num)]
  linear_combination -e1

/-- The second elimination step of Lemma 9.3: if `H` is affine along lines on the square and
vanishes on the rows `m = 0` and `m = 1`, then `H` vanishes on the square. -/
theorem LineAffineOnSquare.eq_zero {H : ℤ → ℤ → ZMod (2 ^ s)} (hH : LineAffineOnSquare H)
    (h0 : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n 0 = 0) (h1 : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n 1 = 0) :
    ∀ n m : ℤ, 0 ≤ n → n ≤ 7 → 0 ≤ m → m ≤ 7 → H n m = 0 := by
  -- the anti-diagonals `n + m = i`, `1 ≤ i ≤ 7`, vanish
  have hA : ∀ i : ℤ, 1 ≤ i → i ≤ 7 → ∀ n : ℤ, 0 ≤ n → n ≤ i → H n (i - n) = 0 := by
    intro i hi1 hi7 n hn1 hn2
    have := hH.eq_zero_of_two (j := -1) (by norm_num) i (i - 1) i
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (by norm_num) (by rw [show -1 * (i - 1) + i = 1 by ring]; exact h1 _ (by omega) (by omega))
      (by rw [show -1 * i + i = 0 by ring]; exact h0 _ (by omega) (by omega))
    have h' := this n hn1 (by omega) (by omega) (by omega)
    rwa [show -1 * n + i = i - n by ring] at h'
  -- the rows `m ≤ 6` vanish, as they vanish at `n = 0` and `n = 1`
  have hR : ∀ m : ℤ, 0 ≤ m → m ≤ 6 → ∀ n : ℤ, 0 ≤ n → n ≤ 7 → H n m = 0 := by
    intro m hm0 hm6 n hn0 hn7
    have e0 : H 0 m = 0 := by
      rcases eq_or_lt_of_le hm0 with rfl | hm
      · exact h0 0 (by norm_num) (by norm_num)
      · simpa using hA m (by omega) (by omega) 0 le_rfl (by omega)
    have e1 : H 1 m = 0 := by
      have := hA (m + 1) (by omega) (by omega) 1 (by norm_num) (by omega)
      rwa [show m + 1 - 1 = m by ring] at this
    have := hH.eq_zero_of_two (j := 0) (by norm_num) m 0 1 ⟨by omega, by omega, by omega,
      by omega⟩ ⟨by omega, by omega, by omega, by omega⟩ (by decide) (by simpa using e0)
      (by simpa using e1)
    simpa using this n hn0 hn7 (by omega) (by omega)
  intro n m hn0 hn7 hm0 hm7
  rcases lt_or_eq_of_le hm7 with hm | rfl
  · exact hR m hm0 (by omega) n hn0 hn7
  -- the top row `m = 7`
  rcases lt_trichotomy n 1 with hn | rfl | hn
  · obtain rfl : n = 0 := by omega
    simpa using hA 7 (by norm_num) (by norm_num) 0 le_rfl (by norm_num)
  · have := hH.eq_zero_of_two (j := -1) (by norm_num) 8 2 3 (by norm_num) (by norm_num)
      (by decide) (by norm_num [hR 6 (by norm_num) (by norm_num) 2])
      (by norm_num [hR 5 (by norm_num) (by norm_num) 3])
    simpa using this 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · have e5 := hR 5 (by norm_num) (by norm_num) (n - 2) (by omega) (by omega)
    have e6 := hR 6 (by norm_num) (by norm_num) (n - 1) (by omega) (by omega)
    have := hH.eq_zero_of_two (j := 1) (by norm_num) (7 - n) (n - 2) (n - 1)
      ⟨by omega, by omega, by omega, by omega⟩ ⟨by omega, by omega, by omega, by omega⟩
      (by norm_num) (by rw [show 1 * (n - 2) + (7 - n) = 5 by ring]; exact e5)
      (by rw [show 1 * (n - 1) + (7 - n) = 6 by ring]; exact e6)
    have h' := this n hn0 hn7 (by omega) (by omega)
    rwa [show 1 * n + (7 - n) = 7 by ring] at h'

/-- In `ℤ/2^sℤ`, `s ≥ 2`, an element killed by `4` is a multiple of `q/4 = 2^(s-2)`. -/
theorem exists_eq_mul_of_four_mul_eq_zero (hs : 2 ≤ s) {x : ZMod (2 ^ s)} (hx : 4 * x = 0) :
    ∃ d : ℤ, x = d * 2 ^ (s - 2) := by
  have h4 : ((4 * x.val : ℕ) : ZMod (2 ^ s)) = 0 := by
    push_cast; rw [ZMod.natCast_zmod_val]; exact hx
  rw [ZMod.natCast_eq_zero_iff] at h4
  generalize hv : x.val = v at h4
  have hpow : 2 ^ s = 4 * 2 ^ (s - 2) := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]; congr 1; omega
  rw [hpow] at h4
  obtain ⟨d, hd⟩ := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h4
  refine ⟨d, ?_⟩
  rw [← ZMod.natCast_zmod_val x, hv, hd]
  push_cast
  ring

/-- **Concatenation lemma** (Greenfeld–Tao, Lemma 9.3): a function on the square `{0, …, 7}²`
with values in `ℤ/qℤ`, `q = 2^s`, `s ≥ 2`, that is affine along every horizontal line, diagonal
and anti-diagonal agrees on the square with a pseudo-affine function. -/
theorem LineAffineOnSquare.exists_pseudoAffine (hs : 2 ≤ s) {G : ℤ → ℤ → ZMod (2 ^ s)}
    (hG : LineAffineOnSquare G) : ∃ A B C D : ℤ, ∀ n m : ℤ, 0 ≤ n → n ≤ 7 → 0 ≤ m → m ≤ 7 →
      G n m = pseudoAffine s A B C D n m := by
  obtain ⟨α₀, β₀, hr⟩ := hG 0 (by norm_num) 0
  obtain ⟨α₁, β₁, hd⟩ := hG 1 (by norm_num) 0
  simp only [zero_mul, one_mul, add_zero] at hr hd
  have hβ : β₁ = β₀ := by
    have e1 := hr 0 le_rfl (by norm_num) le_rfl (by norm_num)
    have e2 := hd 0 le_rfl (by norm_num) le_rfl (by norm_num)
    push_cast at e1 e2
    rw [e1] at e2
    linear_combination -e2
  set A : ℤ := (α₀.val : ℤ)
  set B : ℤ := ((α₁ - α₀).val : ℤ)
  set C : ℤ := (β₀.val : ℤ)
  have hA : (A : ZMod (2 ^ s)) = α₀ := by simp [A]
  have hB : (B : ZMod (2 ^ s)) = α₁ - α₀ := by simp [B]
  have hC : (C : ZMod (2 ^ s)) = β₀ := by simp [C]
  -- subtract the affine part
  have hH₁ := hG.sub (lineAffineOnSquare_pseudoAffine hs A B C 0)
  have z0 : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → G n 0 - pseudoAffine s A B C 0 n 0 = 0 := by
    intro n h1 h2
    rw [hr n h1 h2 le_rfl (by norm_num)]
    unfold pseudoAffine; push_cast; rw [hA, hC]; ring
  have zd : ∀ n : ℤ, 0 ≤ n → n ≤ 7 → G n n - pseudoAffine s A B C 0 n n = 0 := by
    intro n h1 h2
    rw [hd n h1 h2 h1 h2]
    unfold pseudoAffine; push_cast; rw [hA, hB, hC, hβ]; ring
  obtain ⟨α, hα4, hα⟩ := hH₁.row_one z0 zd
  obtain ⟨d, hdα⟩ := exists_eq_mul_of_four_mul_eq_zero hs hα4
  refine ⟨A, B, C, -d, ?_⟩
  -- subtract the full pseudo-affine function
  have hH := hG.sub (lineAffineOnSquare_pseudoAffine hs A B C (-d))
  have key : ∀ n m : ℤ, pseudoAffine s A B C (-d) n m =
      pseudoAffine s A B C 0 n m - (d : ZMod (2 ^ s)) * 2 ^ (s - 2) * (m * (m - n)) := by
    intro n m; unfold pseudoAffine; push_cast; ring
  have hz := hH.eq_zero
    (fun n h1 h2 => by have := z0 n h1 h2; rw [key]; linear_combination this)
    (fun n h1 h2 => by
      have := hα n h1 h2
      rw [key, hdα] at *
      linear_combination this)
  intro n m h1 h2 h3 h4
  exact sub_eq_zero.mp (hz n m h1 h2 h3 h4)

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku

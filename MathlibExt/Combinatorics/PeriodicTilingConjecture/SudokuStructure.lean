/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.TwoAdic
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.PseudoAffineStructure
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Tetris

/-!
# The structure of Sudoku solutions

Section 9 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling conjecture*,
Ann. of Math. 200 (2024): for `q = 2^s₀` large enough and board width `N = q²`, every Sudoku
solution with good columns is non-periodic (Theorem 7.8).

We argue by contradiction from a periodic solution, whose columns then share one period `P`, so
that all upper densities of the paper become averages over one period. Good columns give weak
digit equidistribution (Lemma 9.1), hence pseudo-affine structure (Proposition 9.4), an odd
vertical coefficient (Proposition 9.5), and a shear in normal form (Proposition 9.6). The Tetris
move `F*(n, m) = F(n, q m)` of a periodic solution in normal form is again a periodic Sudoku
solution, with period `P / q`, and has a shear in normal form (Proposition 9.7): this is an
infinite descent on the period. We take `s₀ = 10`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

namespace Sudoku

open Finset

variable {s₀ N : ℕ}

/-- A Sudoku solution is in **normal form** (9.3) if `F (n, m) = m + D (q/4) m (m - n)` for some
`D`, all `1 ≤ n ≤ N` and all `m ∉ qℤ`. -/
def IsNormalForm (s₀ N : ℕ) (F : ℕ → ℤ → ZMod (2 ^ s₀)) : Prop :=
  ∃ D : ℤ, ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, (m : ZMod (2 ^ s₀)) ≠ 0 →
    F n m = pseudoAffine s₀ 0 1 0 D n m

/-- A shear `(n, m) ↦ b F (n, m + a n + c)`, `b` odd, of a Sudoku solution is a Sudoku
solution (Proposition 7.7). -/
theorem isSudoku_shear {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    (a c : ℤ) {b : ℤ} (hb : Odd b) :
    IsSudoku s₀ N (fun n m => (b : ZMod (2 ^ s₀)) * F n (1 * m + a * n + c)) :=
  (hF.affine 1 a c).mul_odd hb

/-- A shear of a function with `P`-periodic columns has `P`-periodic columns. -/
theorem colPeriodic_shear {P : ℕ} {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hper : ColPeriodic N P F)
    (a c b : ℤ) : ColPeriodic N P (fun n m => (b : ZMod (2 ^ s₀)) * F n (1 * m + a * n + c)) := by
  intro n h1 h2 m
  simp only
  rw [show 1 * (m + P) + a * n + c = (1 * m + a * n + c) + P by ring, hper n h1 h2]

/-- **Good columns imply weak digit equidistribution** (Greenfeld–Tao, Lemma 9.1, for the digit
`q/2`): if `F` has good columns, then it has weak digit equidistribution over the window
`{1, …, N} × {0, …, P - 1}` for every `P` divisible by `q`. -/
theorem weakEquidistribution_of_hasGoodColumns {F : ℕ → ℤ → ZMod (2 ^ s₀)}
    (hF : HasGoodColumns s₀ N F) {P : ℕ} (hqP : 2 ^ s₀ ∣ P) : WeakEquidistribution N P F := by
  unfold WeakEquidistribution countValue
  rw [sum_mul]
  have hcol : ∀ n ∈ Icc 1 N, #{m ∈ range P | F n ((m : ℕ) : ℤ) = half s₀} * 2 ^ s₀ ≤ 2 * P := by
    intro n hn
    simp only [mem_Icc] at hn
    obtain ⟨σ, hσ⟩ := hF n hn.1 hn.2
    have hsub : {m ∈ range P | F n ((m : ℕ) : ℤ) = half s₀} ⊆
        {m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s₀)) = σ.symm (half s₀)} ∪
          {m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s₀)) = σ.symm 0} := by
      intro m hm
      simp only [mem_filter, mem_union] at hm ⊢
      by_cases h0 : σ (((m : ℕ) : ℤ) : ZMod (2 ^ s₀)) = 0
      · exact Or.inr ⟨hm.1, by rw [← h0, Equiv.symm_apply_apply]⟩
      · refine Or.inl ⟨hm.1, ?_⟩
        rw [← hm.2, hσ _ h0, Equiv.symm_apply_apply]
    calc _ ≤ (#{m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s₀)) = σ.symm (half s₀)} +
          #{m ∈ range P | (((m : ℕ) : ℤ) : ZMod (2 ^ s₀)) = σ.symm 0}) * 2 ^ s₀ :=
          Nat.mul_le_mul_right _ ((card_le_card hsub).trans (card_union_le _ _))
      _ ≤ P + P := by
          rw [add_mul]
          exact add_le_add (card_filter_cast_eq_mul_le hqP _) (card_filter_cast_eq_mul_le hqP _)
      _ = 2 * P := by ring
  calc _ ≤ ∑ n ∈ Icc 1 N, 2 * P := sum_le_sum hcol
    _ = 2 * N * P := by rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, smul_eq_mul]; ring

/-- **Odd vertical coefficient** (Greenfeld–Tao, Proposition 9.5): for `s₀ ≥ 3`, if a function
with good columns agrees on the board with a pseudo-affine function `Ψ` wherever `Ψ ≠ 0`, and `Ψ`
does not vanish at two vertically adjacent cells `(n₁, m₁)` and `(n₁, m₁ + 1)` of the board, then
the vertical coefficient `B` of `Ψ` is odd. -/
theorem odd_of_hasGoodColumns (hs : 3 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)}
    (hF : HasGoodColumns s₀ N F) {A B C D : ℤ}
    (hΨ : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, pseudoAffine s₀ A B C D n m ≠ 0 →
      F n m = pseudoAffine s₀ A B C D n m)
    {n₁ : ℕ} (h1 : 1 ≤ n₁) (h2 : n₁ ≤ N) {m₁ : ℤ} (hne1 : pseudoAffine s₀ A B C D n₁ m₁ ≠ 0)
    (hne2 : pseudoAffine s₀ A B C D n₁ (m₁ + 1) ≠ 0) : Odd B := by
  by_contra hB
  have hBe := Int.not_odd_iff_even.mp hB
  obtain ⟨σ, hσ⟩ := hF n₁ h1 h2
  have hhalf : (((2 : ℤ) ^ (s₀ - 1) : ℤ) : ZMod (2 ^ s₀)) = half s₀ := by simp [half]
  -- the zero of `σ` lies in `{x, x + q/2}` whenever `Ψ (n₁, x) ≠ 0`
  have hzero : ∀ x : ℤ, pseudoAffine s₀ A B C D n₁ x ≠ 0 →
      σ.symm 0 = (x : ZMod (2 ^ s₀)) ∨ σ.symm 0 = (x : ZMod (2 ^ s₀)) + half s₀ := by
    intro x hx
    have hx' : pseudoAffine s₀ A B C D n₁ (x + 2 ^ (s₀ - 1)) ≠ 0 := by
      rwa [pseudoAffine_add_half hs hBe]
    have e1 := hΨ n₁ h1 h2 x hx
    have e2 := hΨ n₁ h1 h2 _ hx'
    rw [pseudoAffine_add_half hs hBe, ← e1] at e2
    by_cases hσ1 : σ (x : ZMod (2 ^ s₀)) = 0
    · left; rw [← hσ1, Equiv.symm_apply_apply]
    by_cases hσ2 : σ (((x + 2 ^ (s₀ - 1) : ℤ)) : ZMod (2 ^ s₀)) = 0
    · right; rw [← hσ2, Equiv.symm_apply_apply]; push_cast; rw [← hhalf]; push_cast; ring
    exfalso
    have := σ.injective ((hσ _ hσ2).symm.trans (e2.trans (hσ _ hσ1)))
    apply half_ne_zero (s := s₀) (by omega)
    rw [← hhalf]
    rw [Int.cast_add] at this
    linear_combination this
  have hQ : 2 ^ s₀ = 2 * 2 ^ (s₀ - 1) := by rw [← pow_succ']; congr 1; omega
  have hQ1 : 4 ≤ 2 ^ (s₀ - 1) :=
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ (s₀ - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hlt : 2 ^ (s₀ - 1) < 2 ^ s₀ := by rw [hQ]; linarith
  have hne01 : (1 : ZMod (2 ^ s₀)) ≠ 0 := by
    intro h
    have := natCast_inj_of_lt (s := s₀) (a := 1) (b := 0) (by rw [hQ]; linarith)
      (by positivity) (by exact_mod_cast h)
    exact one_ne_zero this
  have hne1h : (1 : ZMod (2 ^ s₀)) + half s₀ ≠ 0 := by
    intro h
    have := natCast_inj_of_lt (s := s₀) (a := 1 + 2 ^ (s₀ - 1)) (b := 0) (by rw [hQ]; linarith)
      (by positivity) (by simp only [half] at h; push_cast at h ⊢; exact h)
    exact (by positivity : 0 < 1 + 2 ^ (s₀ - 1)).ne' this
  have hneh1 : half s₀ ≠ 1 := by
    intro h
    have := natCast_inj_of_lt (s := s₀) (a := 2 ^ (s₀ - 1)) (b := 1) hlt (by rw [hQ]; linarith)
      (by simp only [half] at h; push_cast at h ⊢; exact h)
    linarith
  rcases hzero m₁ hne1 with h | h <;> rcases hzero (m₁ + 1) hne2 with h' | h' <;>
    rw [h] at h' <;> push_cast at h'
  · exact hne01 (by linear_combination -h')
  · exact hne1h (by linear_combination -h')
  · exact hneh1 (by linear_combination h')
  · exact hne01 (by linear_combination -h')

/-- **Normal form** (Greenfeld–Tao, Proposition 9.6): for `s₀ ≥ 4`, a function on the board that
agrees with a pseudo-affine function with odd vertical coefficient wherever the latter is
non-zero has a shear `(n, m) ↦ b F (n, m + a n + c)`, with `b` odd, in normal form. -/
theorem exists_shear_isNormalForm (hs : 4 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)} {A B C D : ℤ}
    (hB : Odd B)
    (hΨ : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, pseudoAffine s₀ A B C D n m ≠ 0 →
      F n m = pseudoAffine s₀ A B C D n m) :
    ∃ a c b : ℤ, Odd b ∧
      IsNormalForm s₀ N (fun n m => (b : ZMod (2 ^ s₀)) * F n (1 * m + a * n + c)) := by
  obtain ⟨a, c, b, D', hb, h⟩ := exists_normalForm (A := A) (C := C) (D := D) hs hB
  refine ⟨a, c, b, hb, D', fun n h1 h2 m hm => ?_⟩
  have hne := (h n m).1.mpr hm
  simp only [one_mul]
  rw [hΨ n h1 h2 _ hne, (h n m).2]

/-- In normal form, a column period is divisible by `q`. -/
theorem dvd_of_isNormalForm (hs : 3 ≤ s₀) (hN : 1 ≤ N) {F : ℕ → ℤ → ZMod (2 ^ s₀)}
    (hNF : IsNormalForm s₀ N F) {P : ℕ} (hper : ColPeriodic N P F) : 2 ^ s₀ ∣ P := by
  obtain ⟨D, hD⟩ := hNF
  have h4 : 4 ≤ 2 ^ s₀ := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hsmall : ∀ k : ℕ, 1 ≤ k → k ≤ 2 → ((k : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := by
    intro k hk1 hk2 h
    have := natCast_inj_of_lt (s := s₀) (a := k) (b := 0) (by omega) (by omega)
      (by exact_mod_cast h)
    omega
  obtain ⟨m, hm, hmP⟩ : ∃ m : ℤ, (m : ZMod (2 ^ s₀)) ≠ 0 ∧
      ((m + P : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := by
    by_cases h : ((1 + P : ℤ) : ZMod (2 ^ s₀)) = 0
    · refine ⟨2, by exact_mod_cast hsmall 2 (by norm_num) le_rfl, fun h' => ?_⟩
      have : ((1 : ℤ) : ZMod (2 ^ s₀)) = 0 := by
        push_cast at h h' ⊢; linear_combination h' - h
      exact hsmall 1 le_rfl (by norm_num) (by exact_mod_cast this)
    · exact ⟨1, by exact_mod_cast hsmall 1 le_rfl (by norm_num), h⟩
  have e := hper 1 le_rfl hN m
  rw [hD 1 le_rfl hN _ hmP, hD 1 le_rfl hN _ hm] at e
  have := eq_of_pseudoAffine_normal_eq hs D 1 (m + P) m (by exact_mod_cast e)
  have hP0 : ((P : ℕ) : ZMod (2 ^ s₀)) = 0 := by
    push_cast at this; linear_combination this
  exact (ZMod.natCast_eq_zero_iff _ _).mp hP0

/-- In normal form, along the cells `(n₀ + q j, q (m₀ + j))` the solution is `fq (a j + c)` with
`a` odd (the computation (9.6) in the proof of Proposition 9.7). -/
theorem exists_fq_along_of_isNormalForm (hs : 4 ≤ s₀) (hN : N = 2 ^ s₀ * 2 ^ s₀)
    {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) (hNF : IsNormalForm s₀ N F) (n₀ : ℕ)
    (m₀ : ℤ) : ∃ a c : ℤ, Odd a ∧ ∀ j : ℕ, 1 ≤ n₀ + 2 ^ s₀ * j → n₀ + 2 ^ s₀ * j ≤ N →
      F (n₀ + 2 ^ s₀ * j) (2 ^ s₀ * (m₀ + j)) = fq s₀ (a * j + c) := by
  obtain ⟨D, hD⟩ := hNF
  set i : ℤ := 2 ^ s₀ * m₀ - n₀ with hi
  set α : ℤ := 1 + D * 2 ^ (s₀ - 2) * i with hα
  have hαodd : Odd α := odd_one.add_even ⟨D * 2 ^ (s₀ - 3) * i, by
    rw [show s₀ - 2 = (s₀ - 3) + 1 by omega, pow_succ]; ring⟩
  have hqN : 2 ^ s₀ ≤ N := by rw [hN]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hagree : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ((α : ℤ) : ZMod (2 ^ s₀)) * n + ((i * α : ℤ) : ZMod (2 ^ s₀)) ≠ 0 →
      F n (1 * n + i) = ((α : ℤ) : ZMod (2 ^ s₀)) * n + ((i * α : ℤ) : ZMod (2 ^ s₀)) := by
    intro n h1 h2 hne
    have hni : ((n + i : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := by
      intro h; apply hne; push_cast at h ⊢; linear_combination (α : ZMod (2 ^ s₀)) * h
    rw [one_mul, hD n h1 h2 _ hni, pseudoAffine_normal_diag, hα, Int.cast_natCast]
  obtain ⟨a, b, ha, hb, hab⟩ := InS.exists_rep_of_odd hs hqN (hF i 1) _ _
    (odd_val_intCast (by omega) hαodd) hagree
  have haodd : Odd a := (odd_iff_of_intCast_eq (by omega) ha).mpr hαodd
  have hdvd : (2 : ℤ) ^ s₀ ∣ a * n₀ + b := by
    rw [← intCast_eq_zero_iff]
    push_cast
    rw [ha, hb]
    have hq : ((2 : ℤ) : ZMod (2 ^ s₀)) ^ s₀ = 0 := by push_cast; exact two_pow_eq_zero
    push_cast at hq ⊢
    rw [hi]
    push_cast
    linear_combination ((α : ZMod (2 ^ s₀)) * m₀) * hq
  obtain ⟨c, hc⟩ := hdvd
  refine ⟨a, c, haodd, fun j h1 h2 => ?_⟩
  have := hab (n₀ + 2 ^ s₀ * j) h1 h2
  rw [show (1 : ℤ) * ((n₀ + 2 ^ s₀ * j : ℕ) : ℤ) + i = 2 ^ s₀ * (m₀ + j) by push_cast; ring]
    at this
  rw [this, show a * ((n₀ + 2 ^ s₀ * j : ℕ) : ℤ) + b = 2 ^ s₀ * (a * j + c) by
    push_cast; linear_combination hc, fq_mul_pow]

/-- **Weak digit equidistribution after the Tetris move** (in the proof of Proposition 9.7):
if `F` is in normal form and `F*(n, m) = F (n, q m)` has `P'`-periodic columns, then `F*` has
weak digit equidistribution over the period `P'`. -/
theorem weakEquidistribution_tetris (hs : 4 ≤ s₀) (hN : N = 2 ^ s₀ * 2 ^ s₀)
    {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) (hNF : IsNormalForm s₀ N F) {P' : ℕ}
    (hper : ColPeriodic N P' (fun n m => F n (2 ^ s₀ * m))) :
    WeakEquidistribution N P' (fun n m => F n (2 ^ s₀ * m)) := by
  have key : ∀ r : ℕ, r < 2 ^ s₀ → ∀ m : ℕ, ∑ j ∈ range (2 ^ s₀),
      (if F (r + 1 + 2 ^ s₀ * j) (2 ^ s₀ * ((m : ℤ) + j)) = half s₀ then 1 else 0) ≤ 2 := by
    intro r hr m
    obtain ⟨a, c, ha, hac⟩ := exists_fq_along_of_isNormalForm hs hN hF hNF (r + 1) m
    calc _ = #{j ∈ range (2 ^ s₀) | fq s₀ (a * ((j : ℕ) : ℤ) + c) = half s₀} := by
          rw [card_filter]
          refine sum_congr rfl fun j hj => ?_
          simp only [mem_range] at hj
          have hbd : r + 1 + 2 ^ s₀ * j ≤ N := by rw [hN]; nlinarith
          rw [hac j (by omega) hbd]
      _ ≤ 2 := card_filter_fq_eq_le_two ha c _
  have hcolper : ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ,
      F n (2 ^ s₀ * (m + P')) = F n (2 ^ s₀ * m) := fun n h1 h2 m => hper n h1 h2 m
  unfold WeakEquidistribution countValue
  have hsum : ∑ n ∈ Icc 1 N, #{m ∈ range P' | F n (2 ^ s₀ * ((m : ℕ) : ℤ)) = half s₀} ≤
      2 ^ s₀ * P' * 2 := by
    rw [sum_Icc_one_eq_sum_range, hN, sum_range_mul_eq]
    simp_rw [card_filter]
    calc ∑ j ∈ range (2 ^ s₀), ∑ r ∈ range (2 ^ s₀), ∑ m ∈ range P',
          (if F (2 ^ s₀ * j + r + 1) (2 ^ s₀ * ((m : ℕ) : ℤ)) = half s₀ then 1 else 0)
        = ∑ j ∈ range (2 ^ s₀), ∑ r ∈ range (2 ^ s₀), ∑ m ∈ range P',
          (if F (r + 1 + 2 ^ s₀ * j) (2 ^ s₀ * ((m : ℤ) + j)) = half s₀ then 1 else 0) := by
          refine sum_congr rfl fun j hj => sum_congr rfl fun r hr => ?_
          simp only [mem_range] at hj hr
          have hbd : r + 1 + 2 ^ s₀ * j ≤ N := by rw [hN]; nlinarith
          rw [show 2 ^ s₀ * j + r + 1 = r + 1 + 2 ^ s₀ * j by ring]
          have := sum_range_add_eq (P := P')
            (g := fun m => if F (r + 1 + 2 ^ s₀ * j) (2 ^ s₀ * m) = half s₀ then 1 else 0)
            (fun m => by simp only [hcolper _ (by omega) hbd m]) j
          rw [← this]
      _ = ∑ r ∈ range (2 ^ s₀), ∑ m ∈ range P', ∑ j ∈ range (2 ^ s₀),
          (if F (r + 1 + 2 ^ s₀ * j) (2 ^ s₀ * ((m : ℤ) + j)) = half s₀ then 1 else 0) := by
          rw [sum_comm]
          refine sum_congr rfl fun r _ => ?_
          rw [sum_comm]
      _ ≤ ∑ r ∈ range (2 ^ s₀), ∑ m ∈ range P', 2 :=
          sum_le_sum fun r hr => sum_le_sum fun m _ => key r (mem_range.mp hr) m
      _ = 2 ^ s₀ * P' * 2 := by simp only [sum_const, card_range, smul_eq_mul]; ring
  calc _ ≤ 2 ^ s₀ * P' * 2 * 2 ^ s₀ := Nat.mul_le_mul_right _ hsum
    _ = 2 * N * P' := by rw [hN]; ring

/-- **Tetris iteration and infinite descent** (Greenfeld–Tao, Proposition 9.7): for
`q = 2^s₀ ≥ 1024` and `N = q²`, no Sudoku solution in normal form has periodic columns. -/
theorem not_isNormalForm_of_colPeriodic (hs : 10 ≤ s₀) (hN : N = 2 ^ s₀ * 2 ^ s₀) :
    ∀ P : ℕ, 0 < P → ∀ F : ℕ → ℤ → ZMod (2 ^ s₀), IsSudoku s₀ N F → ColPeriodic N P F →
      ¬ IsNormalForm s₀ N F := by
  have hq : 1024 ≤ 2 ^ s₀ := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) hs
  have hN1 : 1 ≤ N := by rw [hN]; nlinarith
  intro P
  induction P using Nat.strong_induction_on with
  | _ P ih =>
  intro hP F hF hper hNF
  obtain ⟨P', rfl⟩ := dvd_of_isNormalForm (by omega) hN1 hNF hper
  have hP' : 0 < P' := Nat.pos_of_mul_pos_left hP
  -- the Tetris move
  set Fs : ℕ → ℤ → ZMod (2 ^ s₀) := fun n m => F n (2 ^ s₀ * m) with hFs_def
  have hFs : IsSudoku s₀ N Fs := by
    have := hF.affine (2 ^ s₀) 0 0
    simpa only [zero_mul, add_zero] using this
  have hpers : ColPeriodic N P' Fs := by
    intro n h1 h2 m
    simp only [hFs_def]
    have := hper n h1 h2 (2 ^ s₀ * m)
    push_cast at this
    rw [mul_add, this]
  have hwde := weakEquidistribution_tetris (by omega) hN hF hNF hpers
  obtain ⟨A, B, C, D, hΨ, n₁, h1, h2, m₁, hne, -⟩ :=
    exists_pseudoAffine_of_weakEquidistribution hs hN hFs hP' hpers hwde
  -- the vertical coefficient of `Ψ*` is odd
  have hB : Odd B := by
    set r := (n₁ - 1) % 2 ^ s₀ with hr
    set j₁ := (n₁ - 1) / 2 ^ s₀ with hj₁
    have hrlt : r < 2 ^ s₀ := Nat.mod_lt _ (by positivity)
    have hn₁ : n₁ = r + 1 + 2 ^ s₀ * j₁ := by
      have := Nat.mod_add_div (n₁ - 1) (2 ^ s₀)
      rw [← hr, ← hj₁] at this
      omega
    have hj₁lt : j₁ < 2 ^ s₀ := by
      rw [hj₁, Nat.div_lt_iff_lt_mul (by positivity)]
      rw [hN] at h2; omega
    obtain ⟨a, c, ha, hac⟩ := exists_fq_along_of_isNormalForm (by omega) hN hF hNF (r + 1)
      (m₁ - j₁)
    refine odd_of_eq_fq_along (by omega) A B C D ((r + 1 : ℕ) : ℤ) (m₁ - j₁) ha c
      (fun j hj hne' => ?_) hj₁lt ?_
    · have hbd : r + 1 + 2 ^ s₀ * j ≤ N := by rw [hN]; nlinarith
      rw [← hac j (by omega) hbd]
      have := hΨ (r + 1 + 2 ^ s₀ * j) (by omega) hbd (m₁ - j₁ + j)
        (by push_cast at hne' ⊢; exact hne')
      simp only [hFs_def] at this
      push_cast at this ⊢
      exact this
    · rw [hn₁] at hne
      push_cast at hne ⊢
      rwa [show m₁ - j₁ + j₁ = m₁ by ring]
  obtain ⟨a, c, b, hb, hNF'⟩ := exists_shear_isNormalForm (by omega) hB hΨ
  have hlt : P' < 2 ^ s₀ * P' := by
    have : 2 ≤ 2 ^ s₀ := by omega
    nlinarith
  exact ih P' hlt hP' _ (isSudoku_shear hFs a c hb) (colPeriodic_shear hpers a c b)
    hNF'

/-- A function on the Sudoku board whose columns are all periodic has columns with a common
period divisible by `q`. -/
theorem exists_colPeriodic {R : Type*} {F : ℕ → ℤ → R} (hF : IsPeriodicSudoku N F) :
    ∃ P : ℕ, 0 < P ∧ 2 ^ s₀ ∣ P ∧ ColPeriodic N P F := by
  have h' : ∀ n : ℕ, ∃ p : ℤ, p ≠ 0 ∧ (1 ≤ n → n ≤ N → ∀ m, F n (m + p) = F n m) := by
    intro n
    by_cases hn : 1 ≤ n ∧ n ≤ N
    · obtain ⟨p, hp0, hp⟩ := hF n hn.1 hn.2
      exact ⟨p, hp0, fun _ _ => hp⟩
    · exact ⟨1, one_ne_zero, fun h1 h2 => absurd ⟨h1, h2⟩ hn⟩
  choose p hp0 hp using h'
  refine ⟨2 ^ s₀ * ∏ n ∈ Icc 1 N, (p n).natAbs, ?_, dvd_mul_right _ _, ?_⟩
  · exact Nat.mul_pos (by positivity) (Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr fun n _ =>
      Int.natAbs_ne_zero.mpr (hp0 n)))
  · intro n h1 h2 m
    have hdvd : (p n).natAbs ∣ 2 ^ s₀ * ∏ n ∈ Icc 1 N, (p n).natAbs :=
      (dvd_prod_of_mem _ (mem_Icc.mpr ⟨h1, h2⟩)).mul_left _
    obtain ⟨k, hk⟩ := (Int.natAbs_dvd_natAbs (a := p n)
      (b := ((2 ^ s₀ * ∏ n ∈ Icc 1 N, (p n).natAbs : ℕ) : ℤ))).mp (by rwa [Int.natAbs_natCast])
    have hper : Function.Periodic (F n) (p n) := hp n h1 h2
    rw [hk, mul_comm]
    exact hper.int_mul k m

/-- **Non-periodicity of Sudoku solutions with good columns** (Greenfeld–Tao, Theorem 7.8): for
every `s₀ ≥ 10`, with `q = 2^s₀` and board width `N = q²`, no Sudoku solution with good columns is
periodic. -/
theorem not_isPeriodicSudoku (hs : 10 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)}
    (hF : IsSudoku s₀ (2 ^ (2 * s₀)) F) (hgood : HasGoodColumns s₀ (2 ^ (2 * s₀)) F) :
    ¬ IsPeriodicSudoku (2 ^ (2 * s₀)) F := by
  intro hperiodic
  have hN : 2 ^ (2 * s₀) = 2 ^ s₀ * 2 ^ s₀ := by rw [two_mul, pow_add]
  obtain ⟨P, hP, hqP, hper⟩ := exists_colPeriodic (s₀ := s₀) hperiodic
  have hwde := weakEquidistribution_of_hasGoodColumns hgood hqP
  obtain ⟨A, B, C, D, hΨ, n₁, h1, h2, m₁, hne1, hne2⟩ :=
    exists_pseudoAffine_of_weakEquidistribution hs hN hF hP hper hwde
  have hB := odd_of_hasGoodColumns (by omega) hgood hΨ h1 h2 hne1 hne2
  obtain ⟨a, c, b, hb, hNF⟩ := exists_shear_isNormalForm (by omega) hB hΨ
  exact not_isNormalForm_of_colPeriodic hs hN P hP _ (isSudoku_shear hF a c hb)
    (colPeriodic_shear hper a c b) hNF

end Sudoku

/-- **Non-periodicity of Sudoku solutions with good columns** (Greenfeld–Tao, Theorem 7.8): for
some `s₀ ≥ 1`, with `q = 2^s₀` and `N = q²`, no Sudoku solution with good columns is
periodic. -/
theorem sudoku_not_periodic : ∃ s₀ : ℕ, 1 ≤ s₀ ∧ ∀ F : ℕ → ℤ → ZMod (2 ^ s₀),
    IsSudoku s₀ (2 ^ (2 * s₀)) F → HasGoodColumns s₀ (2 ^ (2 * s₀)) F →
      ¬ IsPeriodicSudoku (2 ^ (2 * s₀)) F :=
  ⟨10, by norm_num, fun _ hF hgood => Sudoku.not_isPeriodicSudoku le_rfl hF hgood⟩

end MathlibExt.Combinatorics.PeriodicTiling

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Concatenation
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Counting

/-!
# Weak digit equidistribution implies pseudo-affine structure

Proposition 9.4 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024), for Sudoku solutions whose columns share a period `P`.
Upper densities become averages over the window `{1, …, N} × {0, …, P - 1}`, and the random
`8 × 8` square of the paper becomes a pigeonhole count over the squares of one period.

The weak digit equidistribution hypothesis is only used for the digit `q/2`. Along a line of the
board, the bad coset of the line has at most as many points in `{1, …, N}` as the line has cells
with value `q/2`; summing over the lines of slope `-1`, `0`, `1` of one period gives at most
`384 q P` bad squares among the `(N - 7) P` squares of a period, so a good square exists once
`q ≥ 1024`. (This bound is `O(1/q)`, slightly better than the `O(log q / q)` of the paper.)
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

open Finset

variable {s₀ N : ℕ}

/-- The number of cells `(n, m)` with `1 ≤ n ≤ N` and `0 ≤ m < P` at which `F` takes the value
`v`. -/
def countValue (N P : ℕ) (F : ℕ → ℤ → ZMod (2 ^ s₀)) (v : ZMod (2 ^ s₀)) : ℕ :=
  ∑ n ∈ Icc 1 N, #{m ∈ range P | F n ((m : ℕ) : ℤ) = v}

/-- **Weak digit equidistribution** over one period, for the digit `q/2`: the digit `q/2` occurs
in at most a proportion `2/q` of the cells of the window `{1, …, N} × {0, …, P - 1}`. -/
def WeakEquidistribution (N P : ℕ) (F : ℕ → ℤ → ZMod (2 ^ s₀)) : Prop :=
  countValue N P F (half s₀) * 2 ^ s₀ ≤ 2 * N * P

/-- The cell `n` of the line `m = j n + i` lies in the bad coset of the representation
`R j i = (a, b)` of that line, that is, `a n + b ≡ 0` modulo `q`. -/
abbrev IsBad (s₀ : ℕ) (R : ℤ → ℤ → ℤ × ℤ) (j i : ℤ) (n : ℕ) : Prop :=
  (((R j i).1 * n + (R j i).2 : ℤ) : ZMod (2 ^ s₀)) = 0

/-- For a Sudoku solution with periodic columns, a choice of representation
`F (n, j n + i) = fq (a n + b)` of every line (Lemma 8.1) that is periodic in the intercept. -/
theorem exists_lineRep (hs : 1 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    {P : ℕ} (hper : ColPeriodic N P F) :
    ∃ R : ℤ → ℤ → ℤ × ℤ, (∀ j i : ℤ, R j (i + P) = R j i) ∧
      (∀ (j i : ℤ) (n : ℕ), 1 ≤ n → n ≤ N →
        F n (j * n + i) = fq s₀ ((R j i).1 * n + (R j i).2)) ∧
      (∀ j i : ℤ, ((R j i).1 : ZMod (2 ^ s₀)) ≠ 0 ∨ ((R j i).2 : ZMod (2 ^ s₀)) ≠ 0) := by
  have h := fun j i : ℤ => InS.exists_affine hs (hF i j)
  choose a b hab hne using h
  refine ⟨fun j i => (a j (i % P), b j (i % P)), fun j i => by simp, ?_, fun j i => hne _ _⟩
  intro j i n h1 h2
  have := hab j (i % P) n h1 h2
  simp only at this ⊢
  rw [← this, ← hper.emod h1 h2, ← hper.emod h1 h2 (j * n + i % P), Int.add_emod_emod]

section Counting

variable {F : ℕ → ℤ → ZMod (2 ^ s₀)} {R : ℤ → ℤ → ℤ × ℤ}

/-- Along a line, the bad coset has at most as many cells in `{1, …, N}` as the line has cells
with value `q/2` (the double counting of Lemma 9.2). -/
theorem card_isBad_le (hs : 1 ≤ s₀) (hN : 0 < N) (hqN : 2 ^ s₀ ∣ N)
    (hR2 : ∀ (j i : ℤ) (n : ℕ), 1 ≤ n → n ≤ N →
      F n (j * n + i) = fq s₀ ((R j i).1 * n + (R j i).2))
    (hR3 : ∀ j i : ℤ, ((R j i).1 : ZMod (2 ^ s₀)) ≠ 0 ∨ ((R j i).2 : ZMod (2 ^ s₀)) ≠ 0)
    (j i : ℤ) :
    #{n ∈ Icc 1 N | IsBad s₀ R j i n} ≤ #{n ∈ Icc 1 N | F n (j * ((n : ℕ) : ℤ) + i) = half s₀} :=
  (card_filter_eq_zero_le_card_filter_eq_half hs hN hqN (hR3 j i)).trans <| by
    refine card_le_card fun n hn => ?_
    simp only [mem_filter, mem_Icc] at hn ⊢
    refine ⟨hn.1, ?_⟩
    rw [hR2 j i n hn.1.1 hn.1.2, fq_eq_cast_of_cast_ne_zero (hn.2 ▸ half_ne_zero hs), hn.2]

/-- Summing over the lines of slope `j` of one period: the bad cells number at most the cells
of the window with value `q/2`. -/
theorem sum_card_isBad_le (hs : 1 ≤ s₀) (hN : 0 < N) (hqN : 2 ^ s₀ ∣ N) {P : ℕ}
    (hper : ColPeriodic N P F)
    (hR2 : ∀ (j i : ℤ) (n : ℕ), 1 ≤ n → n ≤ N →
      F n (j * n + i) = fq s₀ ((R j i).1 * n + (R j i).2))
    (hR3 : ∀ j i : ℤ, ((R j i).1 : ZMod (2 ^ s₀)) ≠ 0 ∨ ((R j i).2 : ZMod (2 ^ s₀)) ≠ 0)
    (j : ℤ) :
    ∑ i ∈ range P, #{n ∈ Icc 1 N | IsBad s₀ R j i n} ≤ countValue N P F (half s₀) := by
  refine (sum_le_sum fun (i : ℕ) _ => card_isBad_le hs hN hqN hR2 hR3 j (i : ℤ)).trans_eq ?_
  unfold countValue
  simp_rw [card_filter]
  rw [sum_comm]
  refine sum_congr rfl fun n hn => ?_
  simp only [mem_Icc] at hn
  have := sum_range_add_eq (P := P) (g := fun m => if F n m = half s₀ then 1 else 0)
    (fun m => by simp only [hper n hn.1 hn.2]) (j * n)
  rw [← this]
  refine sum_congr rfl fun i _ => ?_
  rw [add_comm]

/-- **Existence of a good square** (the first step of Proposition 9.4): for `q ≥ 1024` and
`N = q²`, some `8 × 8` square of the board meets no bad coset of a horizontal line, diagonal or
anti-diagonal through it. -/
theorem exists_good_square (hs : 10 ≤ s₀) (hN : N = 2 ^ s₀ * 2 ^ s₀) {P : ℕ} (hP : 0 < P)
    (hper : ColPeriodic N P F) (hwde : WeakEquidistribution N P F)
    (hR1 : ∀ j i : ℤ, R j (i + P) = R j i)
    (hR2 : ∀ (j i : ℤ) (n : ℕ), 1 ≤ n → n ≤ N →
      F n (j * n + i) = fq s₀ ((R j i).1 * n + (R j i).2))
    (hR3 : ∀ j i : ℤ, ((R j i).1 : ZMod (2 ^ s₀)) ≠ 0 ∨ ((R j i).2 : ZMod (2 ^ s₀)) ≠ 0) :
    ∃ n₀ : ℕ, 1 ≤ n₀ ∧ n₀ + 7 ≤ N ∧ ∃ m₀ : ℤ, ∀ j : ℤ, (j = -1 ∨ j = 0 ∨ j = 1) →
      ∀ dn dm : ℕ, dn < 8 → dm < 8 →
        ¬ IsBad s₀ R j (m₀ + dm - j * ((n₀ + dn : ℕ) : ℤ)) (n₀ + dn) := by
  have hq : 1024 ≤ 2 ^ s₀ := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) hs
  have hN0 : 0 < N := by rw [hN]; positivity
  have hqN : 2 ^ s₀ ∣ N := ⟨2 ^ s₀, hN⟩
  by_contra hcon
  push Not at hcon
  set S : Finset (ℕ × ℕ) := Icc 1 (N - 7) ×ˢ range P with hS
  set K : Finset (ℤ × ℕ × ℕ) := ({-1, 0, 1} : Finset ℤ) ×ˢ (range 8 ×ˢ range 8) with hK
  let hit : ℤ × ℕ × ℕ → ℕ × ℕ → Prop := fun k x =>
    IsBad s₀ R k.1 (((x.2 : ℕ) : ℤ) + ((k.2.2 : ℕ) : ℤ) - k.1 * ((x.1 + k.2.1 : ℕ) : ℤ))
      (x.1 + k.2.1)
  -- every square is hit by some line
  have h1 : #S ≤ ∑ k ∈ K, #{x ∈ S | hit k x} := by
    rw [card_eq_sum_ones]
    simp_rw [card_filter]
    rw [sum_comm]
    refine sum_le_sum fun x hx => ?_
    simp only [hS, mem_product, mem_Icc, mem_range] at hx
    obtain ⟨j, hj, dn, dm, hdn, hdm, hbad⟩ := hcon x.1 hx.1.1 (by omega) x.2
    have hk : (j, dn, dm) ∈ K := by
      simp only [hK, mem_product, mem_insert, mem_singleton, mem_range]
      exact ⟨by omega, hdn, hdm⟩
    refine le_trans ?_ (single_le_sum (f := fun k => if hit k x then 1 else 0)
      (fun _ _ => Nat.zero_le _) hk)
    simp only [hit]
    rw [ite_eq_left_iff.mpr (fun h => absurd hbad h)]
  -- each line direction and offset hits few squares
  have h2 : ∀ k ∈ K, #{x ∈ S | hit k x} ≤ countValue N P F (half s₀) := by
    rintro ⟨j, dn, dm⟩ hk
    simp only [hK, mem_product, mem_range] at hk
    refine le_trans ?_ (sum_card_isBad_le (by omega) hN0 hqN hper hR2 hR3 j)
    rw [hS, card_filter, sum_product]
    have hshift : ∀ n₀ : ℕ, ∑ m₀ ∈ range P, (if hit (j, dn, dm) (n₀, m₀) then 1 else 0) =
        ∑ i ∈ range P, (if IsBad s₀ R j i (n₀ + dn) then 1 else 0) := by
      intro n₀
      have := sum_range_add_eq (P := P)
        (g := fun i => if IsBad s₀ R j i (n₀ + dn) then 1 else 0)
        (fun i => by simp only [IsBad, hR1]) (dm - j * ((n₀ + dn : ℕ) : ℤ))
      rw [← this]
      refine sum_congr rfl fun m₀ _ => ?_
      simp only [hit]
      congr 2
      ring
    simp_rw [hshift]
    rw [sum_comm]
    refine sum_le_sum fun i _ => ?_
    rw [card_filter]
    have himg : ∑ n₀ ∈ Icc 1 (N - 7), (if IsBad s₀ R j i (n₀ + dn) then 1 else 0) =
        ∑ n ∈ (Icc 1 (N - 7)).image (· + dn), (if IsBad s₀ R j i n then 1 else 0) := by
      rw [sum_image (fun a _ b _ h => by simpa using h)]
    rw [himg]
    refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => Nat.zero_le _)
    intro n hn
    simp only [mem_image, mem_Icc] at hn ⊢
    omega
  have hcardS : #S = (N - 7) * P := by
    rw [hS, card_product, Nat.card_Icc, card_range, Nat.add_sub_cancel]
  have hcardK : #K = 192 := by rw [hK]; rfl
  have h3 : (N - 7) * P ≤ 192 * countValue N P F (half s₀) := by
    rw [← hcardS, ← hcardK, ← smul_eq_mul, ← sum_const]
    exact h1.trans (sum_le_sum h2)
  -- compare with weak equidistribution
  unfold WeakEquidistribution at hwde
  set c := countValue N P F (half s₀)
  set q := 2 ^ s₀
  have h4 : (N - 7) * P * q ≤ 384 * N * P := by nlinarith
  have h5 : (N - 7) * q ≤ 384 * N := by
    have : (N - 7) * q * P ≤ 384 * N * P := by linarith [h4]
    exact Nat.le_of_mul_le_mul_right this hP
  have h7 : 7 ≤ N := by rw [hN]; nlinarith
  obtain ⟨M, hM⟩ : ∃ M, N = M + 7 := ⟨N - 7, by omega⟩
  rw [hM, Nat.add_sub_cancel] at h5
  rw [hM] at hN
  nlinarith

end Counting

section Propagation

variable {F : ℕ → ℤ → ZMod (2 ^ s₀)}

/-- For a Sudoku solution `F` and `s₀ ≥ 4`: if `F` agrees with the pseudo-affine function `Ψ`
wherever `Ψ ≠ 0` on eight consecutive cells of a non-vertical line of the board, then it does so
on the whole line (Proposition 8.2). -/
theorem eq_pseudoAffine_line (hs : 4 ≤ s₀) (hF : IsSudoku s₀ N F) (A B C D j i : ℤ) {n₁ : ℕ}
    (h1 : 1 ≤ n₁) (h2 : n₁ + 7 ≤ N)
    (h : ∀ n : ℕ, n₁ ≤ n → n ≤ n₁ + 7 → pseudoAffine s₀ A B C D n (j * n + i) ≠ 0 →
      F n (j * n + i) = pseudoAffine s₀ A B C D n (j * n + i)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → pseudoAffine s₀ A B C D n (j * n + i) ≠ 0 →
      F n (j * n + i) = pseudoAffine s₀ A B C D n (j * n + i) := by
  obtain ⟨α, β, hαβ⟩ := pseudoAffine_line (s := s₀) (by omega) A B C D j i
  have e : ∀ n : ℕ, pseudoAffine s₀ A B C D n (j * n + i) = α * (n : ZMod (2 ^ s₀)) + β := by
    intro n; rw [hαβ n, Int.cast_natCast]
  have hr := InS.rigidity hs (hF i j) h1 h2 α β (fun n hn1 hn2 hne => by
    rw [← e n] at hne ⊢; exact h n hn1 hn2 hne)
  intro n hn1 hn2 hne
  rw [e n] at hne ⊢
  exact hr n hn1 hn2 hne

/-- **Propagation** (the second step of Proposition 9.4): for a Sudoku solution `F`, `s₀ ≥ 4` and
`N ≥ 16`, if `F` agrees with a pseudo-affine function `Ψ` on an `8 × 8` square of the board, then
`F = Ψ` wherever `Ψ ≠ 0` on the whole board. -/
theorem eq_pseudoAffine_of_square (hs : 4 ≤ s₀) (hN : 16 ≤ N) (hF : IsSudoku s₀ N F)
    (A B C D : ℤ) {n₀ : ℕ} (h1 : 1 ≤ n₀) (h2 : n₀ + 7 ≤ N) (m₀ : ℤ)
    (hsq : ∀ dn dm : ℕ, dn < 8 → dm < 8 →
      F (n₀ + dn) (m₀ + dm) = pseudoAffine s₀ A B C D ((n₀ + dn : ℕ) : ℤ) (m₀ + dm)) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, pseudoAffine s₀ A B C D n m ≠ 0 →
      F n m = pseudoAffine s₀ A B C D n m := by
  set Ψ := pseudoAffine s₀ A B C D with hΨ
  -- a row on which `F = Ψ` at eight consecutive cells is good
  have row : ∀ (m : ℤ) (n₁ : ℕ), 1 ≤ n₁ → n₁ + 7 ≤ N →
      (∀ n : ℕ, n₁ ≤ n → n ≤ n₁ + 7 → Ψ n m ≠ 0 → F n m = Ψ n m) →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m ≠ 0 → F n m = Ψ n m := by
    intro m n₁ hn₁ hn₁' h n hn hn'
    have := eq_pseudoAffine_line hs hF A B C D 0 m hn₁ hn₁' (by simpa using h)
    simpa using this n hn hn'
  -- the base rows `m₀ ≤ m ≤ m₀ + 7`
  have base : ∀ m : ℤ, m₀ ≤ m → m ≤ m₀ + 7 →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m ≠ 0 → F n m = Ψ n m := by
    intro m hm hm'
    refine row m n₀ h1 h2 fun n hn hn' _ => ?_
    have := hsq (n - n₀) (m - m₀).toNat (by omega) (by omega)
    rw [Nat.add_sub_cancel' hn, Int.toNat_of_nonneg (by omega), add_sub_cancel] at this
    exact this
  -- extend upwards by one row
  have up : ∀ m : ℤ, (∀ m' : ℤ, m - 7 ≤ m' → m' ≤ m →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m' ≠ 0 → F n m' = Ψ n m') →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n (m + 1) ≠ 0 → F n (m + 1) = Ψ n (m + 1) := by
    intro m hrows
    refine row (m + 1) 9 (by norm_num) (by omega) fun n hn9 hn16 => ?_
    have := eq_pseudoAffine_line hs hF A B C D 1 (m + 1 - n) (n₁ := n - 8) (by omega)
      (by omega) (fun n' hn' hn'' => hrows _ (by omega) (by omega) n'
        (by omega) (by omega))
    have h' := this n (by omega) (by omega)
    rwa [show (1 : ℤ) * n + (m + 1 - n) = m + 1 by ring] at h'
  -- extend downwards by one row
  have down : ∀ m : ℤ, (∀ m' : ℤ, m + 1 ≤ m' → m' ≤ m + 8 →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m' ≠ 0 → F n m' = Ψ n m') →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m ≠ 0 → F n m = Ψ n m := by
    intro m hrows
    refine row m 1 le_rfl (by omega) fun n hn1 hn8 => ?_
    have := eq_pseudoAffine_line hs hF A B C D 1 (m - n) (n₁ := n + 1) (by omega)
      (by omega) (fun n' hn' hn'' => hrows _ (by omega) (by omega) n'
        (by omega) (by omega))
    have h' := this n hn1 (by omega)
    rwa [show (1 : ℤ) * n + (m - n) = m by ring] at h'
  have all : ∀ k : ℕ, ∀ m : ℤ, m₀ - k ≤ m → m ≤ m₀ + 7 + k →
      ∀ n : ℕ, 1 ≤ n → n ≤ N → Ψ n m ≠ 0 → F n m = Ψ n m := by
    intro k
    induction k with
    | zero => intro m hm hm'; exact base m (by simpa using hm) (by simpa using hm')
    | succ k ih =>
      intro m hm hm'
      push_cast at hm hm'
      rcases eq_or_lt_of_le hm with rfl | hm
      · exact down _ fun m' h1 h2 => ih m' (by omega) (by omega)
      rcases eq_or_lt_of_le hm' with rfl | hm'
      · have := up (m₀ + 7 + k) fun m' h1 h2 => ih m' (by omega) (by omega)
        rwa [show m₀ + 7 + k + 1 = m₀ + 7 + (k + 1 : ℕ) by push_cast; ring] at this
      exact ih m (by omega) (by omega)
  intro n hn hn' m
  exact all (m - m₀).natAbs m (by omega) (by omega) n hn hn'

end Propagation

/-- **Weak digit equidistribution implies pseudo-affine structure** (Greenfeld–Tao,
Proposition 9.4), for Sudoku solutions with columns of a common period `P`, `q = 2^s₀ ≥ 1024` and
`N = q²`: there is a pseudo-affine function `Ψ` with `F = Ψ` wherever `Ψ ≠ 0`, and `Ψ` does not
vanish at two vertically adjacent cells of some column. -/
theorem exists_pseudoAffine_of_weakEquidistribution (hs : 10 ≤ s₀) (hN : N = 2 ^ s₀ * 2 ^ s₀)
    {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) {P : ℕ} (hP : 0 < P)
    (hper : ColPeriodic N P F) (hwde : WeakEquidistribution N P F) :
    ∃ A B C D : ℤ, (∀ n : ℕ, 1 ≤ n → n ≤ N → ∀ m : ℤ, pseudoAffine s₀ A B C D n m ≠ 0 →
      F n m = pseudoAffine s₀ A B C D n m) ∧
      ∃ n₁ : ℕ, 1 ≤ n₁ ∧ n₁ ≤ N ∧ ∃ m₁ : ℤ, pseudoAffine s₀ A B C D n₁ m₁ ≠ 0 ∧
        pseudoAffine s₀ A B C D n₁ (m₁ + 1) ≠ 0 := by
  have hq : 1024 ≤ 2 ^ s₀ := by
    calc (1024 : ℕ) = 2 ^ 10 := by norm_num
      _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) hs
  have hN16 : 16 ≤ N := by rw [hN]; nlinarith
  obtain ⟨R, hR1, hR2, hR3⟩ := exists_lineRep (by omega) hF hper
  obtain ⟨n₀, h1, h2, m₀, hgood⟩ := exists_good_square hs hN hP hper hwde hR1 hR2 hR3
  -- `F` is affine along lines on the good square
  set G : ℤ → ℤ → ZMod (2 ^ s₀) := fun n m => F (n₀ + n.toNat) (m₀ + m) with hG
  have hGaff : LineAffineOnSquare G := by
    intro j hj i
    set i' : ℤ := m₀ + i - j * n₀
    refine ⟨((R j i').1 : ZMod (2 ^ s₀)), (((R j i').1 * n₀ + (R j i').2 : ℤ) : ZMod (2 ^ s₀)),
      fun n hn0 hn7 hm0 hm7 => ?_⟩
    have hb := hgood j hj n.toNat (j * n + i).toNat (by omega) (by omega)
    have e1 : (((n₀ + n.toNat : ℕ) : ℤ)) = n₀ + n := by push_cast; omega
    have e2 : m₀ + ((j * n + i).toNat : ℤ) - j * (((n₀ + n.toNat : ℕ) : ℤ)) = i' := by
      rw [e1, Int.toNat_of_nonneg hm0]; ring
    rw [e2] at hb
    have hF' := hR2 j i' (n₀ + n.toNat) (by omega) (by omega)
    rw [e1, show j * (n₀ + n) + i' = m₀ + (j * n + i) by ring] at hF'
    simp only [hG]
    have hb' : (((R j i').1 * ((n₀ : ℤ) + n) + (R j i').2 : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := by
      unfold IsBad at hb; rwa [e1] at hb
    rw [hF', fq_eq_cast_of_cast_ne_zero hb']
    push_cast
    ring
  obtain ⟨A, B, C, D, hABCD⟩ := hGaff.exists_pseudoAffine (by omega)
  obtain ⟨A', B', C', hshift⟩ := pseudoAffine_sub (s := s₀) A B C D n₀ m₀
  have hsq : ∀ dn dm : ℕ, dn < 8 → dm < 8 →
      F (n₀ + dn) (m₀ + dm) = pseudoAffine s₀ A' B' C' D ((n₀ + dn : ℕ) : ℤ) (m₀ + dm) := by
    intro dn dm hdn hdm
    have := hABCD dn dm (by omega) (by omega) (by omega) (by omega)
    simp only [hG, Int.toNat_natCast] at this
    rw [this, ← hshift]
    congr 1 <;> push_cast <;> ring
  have hall := eq_pseudoAffine_of_square (by omega) hN16 hF A' B' C' D h1 h2 m₀ hsq
  refine ⟨A', B', C', D, hall, n₀, h1, by omega, m₀, ?_, ?_⟩
  · have := hsq 0 0 (by norm_num) (by norm_num)
    simp only [add_zero, Nat.cast_zero] at this
    rw [← this]
    exact IsSudoku.ne_zero (by omega) hF h1 (by omega) m₀
  · have := hsq 0 1 (by norm_num) (by norm_num)
    simp only [add_zero, Nat.cast_one] at this
    rw [← this]
    exact IsSudoku.ne_zero (by omega) hF h1 (by omega) _

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku

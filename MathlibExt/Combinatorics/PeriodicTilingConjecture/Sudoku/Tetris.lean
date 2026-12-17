/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.PseudoAffine
public import MathlibExt.Combinatorics.PeriodicTilingConjecture.Sudoku.Counting

/-!
# The vertical coefficient after a Tetris move

The last step of the proof of Proposition 9.7 of R. Greenfeld and T. Tao, *A counterexample to the
periodic tiling conjecture*, Ann. of Math. 200 (2024). Along the cells `(n₀ + q j, m₀ + j)`,
`0 ≤ j < q`, the post-Tetris solution equals `fq (a j + c)` with `a` odd. If a pseudo-affine
function `Ψ` agrees with it there wherever `Ψ ≠ 0`, and `Ψ` does not vanish at one of these cells,
then the vertical coefficient of `Ψ` is odd.

Along these cells `Ψ` is not affine in `j` (the quadratic term contributes `D (q/4) j²`), but its
increments `j ↦ j + 1` have the parity of the vertical coefficient, and its increments
`j ↦ j + 2` are constant; this replaces the "midpoint" argument of the paper.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling.Sudoku

open Finset

variable {s : ℕ}

/-- An affine function `j ↦ a j + c` with `a` odd takes every value of `ℤ/2^sℤ` at some
`0 ≤ j < 2^s`. -/
theorem exists_lt_intCast_eq {a : ℤ} (ha : Odd a) (c : ℤ) (w : ZMod (2 ^ s)) :
    ∃ j : ℕ, j < 2 ^ s ∧ ((a * j + c : ℤ) : ZMod (2 ^ s)) = w := by
  obtain ⟨u, hu⟩ := (isUnit_intCast_of_odd (s := s) ha).exists_right_inv
  refine ⟨((w - c) * u).val, ZMod.val_lt _, ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  linear_combination (w - c) * hu

/-- **Odd vertical coefficient after the Tetris move** (end of the proof of Proposition 9.7): for
`s ≥ 3`, if a pseudo-affine function `Ψ` agrees with `j ↦ fq (a j + c)`, `a` odd, along the cells
`(n₀ + q j, m₀ + j)`, `0 ≤ j < q`, wherever `Ψ ≠ 0`, and `Ψ` does not vanish at one of these
cells, then the vertical coefficient `B` of `Ψ` is odd. -/
theorem odd_of_eq_fq_along (hs : 3 ≤ s) (A B C D n₀ m₀ : ℤ) {a : ℤ} (ha : Odd a) (c : ℤ)
    (hag : ∀ j : ℕ, j < 2 ^ s → pseudoAffine s A B C D (n₀ + 2 ^ s * j) (m₀ + j) ≠ 0 →
      fq s (a * j + c) = pseudoAffine s A B C D (n₀ + 2 ^ s * j) (m₀ + j))
    {j₁ : ℕ} (hj₁ : j₁ < 2 ^ s) (hne : pseudoAffine s A B C D (n₀ + 2 ^ s * j₁) (m₀ + j₁) ≠ 0) :
    Odd B := by
  by_contra hB
  obtain ⟨b, hb⟩ := Int.not_odd_iff_even.mp hB
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 3 := ⟨s - 3, by omega⟩
  have e2 : k + 3 - 2 = k + 1 := by omega
  set ψ : ℤ → ℤ := fun j => A * (n₀ + 2 ^ (k + 3) * j) + B * (m₀ + j) + C +
    D * 2 ^ (k + 3 - 2) * ((m₀ + j) * ((m₀ + j) - (n₀ + 2 ^ (k + 3) * j))) with hψ
  have hφ : ∀ j : ℕ, pseudoAffine (k + 3) A B C D (n₀ + 2 ^ (k + 3) * j) (m₀ + j) =
      ((ψ j : ℤ) : ZMod (2 ^ (k + 3))) := fun j => rfl
  -- consecutive values have the same parity
  have hstep : ∀ j : ℤ, Even (ψ (j + 1) - ψ j) := by
    intro j
    refine ⟨2 ^ (k + 2) * A + b + D * 2 ^ k * (2 * (m₀ + j) + 1 - (n₀ + 2 ^ (k + 3) * j) -
      2 ^ (k + 3) - 2 ^ (k + 3) * (m₀ + j)), ?_⟩
    simp only [hψ, e2, hb]
    ring
  have hpar : ∀ j : ℕ, (Odd (ψ j) ↔ Odd (ψ 0)) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← ih]
      have h := hstep j
      push_cast
      constructor
      · intro h1
        have : ψ j = ψ (j + 1) - (ψ (j + 1) - ψ j) := by ring
        rw [this]; exact h1.sub_even h
      · intro h1
        have : ψ (j + 1) = ψ j + (ψ (j + 1) - ψ j) := by ring
        rw [this]; exact h1.add_even h
  -- increments by two are constant
  have htwo : ∀ j : ℤ, ((ψ (j + 2) : ℤ) : ZMod (2 ^ (k + 3))) =
      ψ j + ((2 * B - 2 * D * 2 ^ (k + 1) * n₀ : ℤ) : ZMod (2 ^ (k + 3))) := by
    intro j
    rw [← Int.cast_add, intCast_eq_intCast_iff]
    refine ⟨-(2 * A + D * ((m₀ + j) + 1) - 2 * D * 2 ^ (k + 1) * ((m₀ + j) + 2 + j)), ?_⟩
    simp only [hψ, e2]
    ring
  have hmod2 : ∀ x y : ℤ, ((x : ℤ) : ZMod (2 ^ (k + 3))) = y → (Odd x ↔ Odd y) :=
    fun x y h => odd_iff_of_intCast_eq (by omega) h
  rcases Int.even_or_odd (ψ 0) with h0 | h0
  · -- all values along the cells are even: they vanish where `a j + c` is odd
    have hzero : ∀ j : ℕ, j < 2 ^ (k + 3) → Odd (a * j + c) → ψ j = (0 : ZMod (2 ^ (k + 3))) := by
      intro j hj hodd
      by_contra hψj
      have h1 := hag j hj (by rwa [hφ])
      rw [fq_eq_cast_of_cast_ne_zero (intCast_ne_zero_of_odd (by omega) hodd), hφ] at h1
      have h2 := (hmod2 _ _ h1).mp hodd
      exact (Int.not_odd_iff_even.mpr (((hpar j).not).mpr (Int.not_odd_iff_even.mpr h0) |>
        Int.not_odd_iff_even.mp)) h2
    set j₀ : ℕ := if Odd c then 0 else 1 with hj₀
    have hj₀odd : ∀ t : ℕ, Odd (a * ((j₀ + 2 * t : ℕ) : ℤ) + c) := by
      intro t
      by_cases hc : Odd c
      · have he : Even (a * (2 * (t : ℤ))) := ⟨a * t, by ring⟩
        simp only [hj₀, hc, ite_true, zero_add]; push_cast
        exact he.add_odd hc
      · have he : Even (a * (2 * (t : ℤ))) := ⟨a * t, by ring⟩
        simp only [hj₀, hc, ite_false]; push_cast
        have hc' := Int.not_odd_iff_even.mp hc
        have : a * (1 + 2 * (t : ℤ)) + c = a + (a * (2 * t) + c) := by ring
        rw [this]
        exact ha.add_even (he.add hc')
    have hpow : 8 ≤ 2 ^ (k + 3) := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have hj₀1 : j₀ ≤ 1 := by simp only [hj₀]; split <;> omega
    have hκ : ((2 * B - 2 * D * 2 ^ (k + 1) * n₀ : ℤ) : ZMod (2 ^ (k + 3))) = 0 := by
      have e0 : ((ψ (j₀ : ℤ) : ℤ) : ZMod (2 ^ (k + 3))) = 0 := by
        have := hzero (j₀ + 2 * 0) (by omega) (hj₀odd 0); simpa using this
      have e1 : ((ψ ((j₀ : ℤ) + 2) : ℤ) : ZMod (2 ^ (k + 3))) = 0 := by
        have := hzero (j₀ + 2 * 1) (by omega) (hj₀odd 1); push_cast at this; simpa using this
      have := htwo j₀
      rw [e1, e0, zero_add] at this
      exact this.symm
    have hper2 : ∀ (j : ℤ) (t : ℕ), ((ψ (j + 2 * t) : ℤ) : ZMod (2 ^ (k + 3))) = ψ j := by
      intro j t
      induction t with
      | zero => simp
      | succ t ih =>
        rw [show j + 2 * ((t + 1 : ℕ) : ℤ) = (j + 2 * t) + 2 by push_cast; ring, htwo, hκ,
          add_zero, ih]
    set j₂ := j₁ % 2
    have hj₂ : ∀ t : ℕ, j₂ + 2 * t < 2 ^ (k + 3) → ((ψ ((j₂ + 2 * t : ℕ) : ℤ) : ℤ) :
        ZMod (2 ^ (k + 3))) = ψ j₁ := by
      intro t _
      have h1 := hper2 j₂ t
      have h2 := hper2 j₂ (j₁ / 2)
      push_cast at h1 h2 ⊢
      rw [h1, ← h2]
      congr 2
      have := Nat.mod_add_div j₁ 2
      omega
    set v := ((ψ j₁ : ℤ) : ZMod (2 ^ (k + 3))) with hv
    have hvne : v ≠ 0 := by rw [hv, ← hφ]; exact hne
    have hfq : ∀ t : ℕ, t < 3 → fq (k + 3) (a * ((j₂ + 2 * t : ℕ) : ℤ) + c) = v := by
      intro t ht
      have hlt : j₂ + 2 * t < 2 ^ (k + 3) := by
        have : j₂ < 2 := Nat.mod_lt _ (by norm_num)
        omega
      have hval := hj₂ t hlt
      rw [hag _ hlt (by rw [hφ, hval]; exact hvne), hφ, hval]
    have hcard := card_filter_fq_eq_le_two (s := k + 3) ha c v
    have hsub : ({j₂, j₂ + 2, j₂ + 4} : Finset ℕ) ⊆
        {j ∈ range (2 ^ (k + 3)) | fq (k + 3) (a * ((j : ℕ) : ℤ) + c) = v} := by
      have : j₂ < 2 := Nat.mod_lt _ (by norm_num)
      intro j hj
      simp only [mem_insert, mem_singleton] at hj
      simp only [mem_filter, mem_range]
      rcases hj with rfl | rfl | rfl
      · exact ⟨by omega, by simpa using hfq 0 (by norm_num)⟩
      · exact ⟨by omega, by simpa using hfq 1 (by norm_num)⟩
      · exact ⟨by omega, by simpa [show j₂ + 2 * 2 = j₂ + 4 by ring] using hfq 2 (by norm_num)⟩
    have h3 : #({j₂, j₂ + 2, j₂ + 4} : Finset ℕ) = 3 := by
      rw [card_insert_of_notMem (by simp), card_insert_of_notMem (by simp), card_singleton]
    have := (card_le_card hsub).trans hcard
    omega
  · -- all values along the cells are odd, hence never zero; compare with the value `2`
    obtain ⟨j, hj, hj2⟩ := exists_lt_intCast_eq (s := k + 3) ha c 2
    have h2ne : (2 : ZMod (2 ^ (k + 3))) ≠ 0 := by
      have := natCast_inj_of_lt (s := k + 3) (a := 2) (b := 0)
        (by calc 2 < 2 ^ 3 := by norm_num
                _ ≤ 2 ^ (k + 3) := Nat.pow_le_pow_right (by norm_num) (by omega))
        (by positivity)
      intro h; exact absurd (this (by exact_mod_cast h)) (by norm_num)
    have hodd := (hpar j).mpr h0
    have h1 := hag j hj (by rw [hφ]; exact intCast_ne_zero_of_odd (by omega) hodd)
    rw [fq_eq_cast_of_cast_ne_zero (by rw [hj2]; exact h2ne), hj2, hφ] at h1
    have := (hmod2 2 (ψ j) (by exact_mod_cast h1)).mpr hodd
    exact absurd this (by decide)

end MathlibExt.Combinatorics.PeriodicTiling.Sudoku

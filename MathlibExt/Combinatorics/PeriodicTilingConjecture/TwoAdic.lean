/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# 2-adically structured functions and Sudoku solutions

Sections 7.1 and 8 of R. Greenfeld and T. Tao, *A counterexample to the periodic tiling
conjecture*, Ann. of Math. 200 (2024). For `q = 2^s₀`, `fq s₀ n` is the last non-zero digit of
`n` in base `q` (and `1` at `n = 0`). The class `S[N]` consists of the sequences
`n ↦ c * fq s₀ (a * n + b)` on `{1, …, N}` with `c` odd, and a Sudoku solution is a function on
the board `{1, …, N} × ℤ` that lies in `S[N]` along every non-vertical line.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PeriodicTiling

/-- The last non-zero digit of `n` in base `q = 2^s₀`, as an element of `ℤ/qℤ`, with the
convention `fq s₀ 0 = 1`. If `n = q^k m` with `q ∤ m`, then `fq s₀ n = m mod q`. -/
noncomputable def fq (s₀ : ℕ) (n : ℤ) : ZMod (2 ^ s₀) :=
  if n = 0 then 1 else ((n / (2 ^ s₀ : ℤ) ^ (padicValInt 2 n / s₀) : ℤ) : ZMod (2 ^ s₀))

/-- **The class `S[N]`** (Definition 7.3): `g n = c * fq s₀ (a * n + b)` for `1 ≤ n ≤ N`, with
`c` odd. -/
def InS (s₀ N : ℕ) (g : ℕ → ZMod (2 ^ s₀)) : Prop :=
  ∃ a b c : ℤ, Odd c ∧ ∀ n : ℕ, 1 ≤ n → n ≤ N → g n = (c : ZMod (2 ^ s₀)) * fq s₀ (a * n + b)

/-- **Sudoku solution** (Definition 7.4): along every non-vertical line `m = j n + i` of the
board `{1, …, N} × ℤ`, the function lies in `S[N]`. (Only the values at `1 ≤ n ≤ N` matter.) -/
def IsSudoku (s₀ N : ℕ) (F : ℕ → ℤ → ZMod (2 ^ s₀)) : Prop :=
  ∀ i j : ℤ, InS s₀ N (fun n => F n (j * n + i))

/-- **Good columns**: every column `m ↦ F n m` agrees with a permutation `σ` of `ℤ/qℤ` (applied
to `m mod q`) wherever that permutation is non-zero. -/
def HasGoodColumns (s₀ N : ℕ) (F : ℕ → ℤ → ZMod (2 ^ s₀)) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N →
    ∃ σ : Equiv.Perm (ZMod (2 ^ s₀)), ∀ m : ℤ, σ m ≠ 0 → F n m = σ m

/-- A Sudoku solution is periodic if each of its columns `m ↦ F n m`, `1 ≤ n ≤ N`, is periodic. -/
def IsPeriodicSudoku (N : ℕ) {R : Type*} (F : ℕ → ℤ → R) : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ N → ∃ P : ℤ, P ≠ 0 ∧ ∀ m, F n (m + P) = F n m

variable {s₀ N : ℕ}

/-! ### The function `fq` -/

theorem fq_eq_cast_of_cast_ne_zero {n : ℤ} (h : (n : ZMod (2 ^ s₀)) ≠ 0) :
    fq s₀ n = (n : ZMod (2 ^ s₀)) := by
  sorry

theorem fq_mul_pow (n : ℤ) : fq s₀ (2 ^ s₀ * n) = fq s₀ n := by
  sorry

theorem fq_odd_mul (hs : 1 ≤ s₀) {a : ℤ} (ha : Odd a) {n : ℤ} (hn : n ≠ 0) :
    fq s₀ (a * n) = (a : ZMod (2 ^ s₀)) * fq s₀ n := by
  sorry

theorem fq_ne_zero (hs : 1 ≤ s₀) (n : ℤ) : fq s₀ n ≠ 0 := by
  sorry

/-! ### Sudoku solutions -/

/-- The standard Sudoku solution `F (n, m) = fq s₀ m` (Example 7.5). -/
theorem isSudoku_standard : IsSudoku s₀ N (fun _ m => fq s₀ m) := by
  sorry

theorem hasGoodColumns_standard : HasGoodColumns s₀ N (fun _ m => fq s₀ m) := by
  sorry

/-- **Affine invariance** (Proposition 7.7(i)). -/
theorem IsSudoku.affine {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) (a b c : ℤ) :
    IsSudoku s₀ N (fun n m => F n (a * m + b * n + c)) := by
  sorry

/-- **Homogeneity** (Proposition 7.7(iii)). -/
theorem IsSudoku.mul_odd (hs : 1 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    {c : ℤ} (hc : Odd c) : IsSudoku s₀ N (fun n m => (c : ZMod (2 ^ s₀)) * F n m) := by
  sorry

/-! ### Statistics of a 2-adic function (Section 8) -/

/-- **Affine representation** (Lemma 8.1): an element of `S[N]` is `fq s₀ (a n + b)` on
`{1, …, N}` for some `a, b` whose affine function `n ↦ a n + b mod q` is not identically zero;
outside the zeros of that affine function, `g` agrees with it. -/
theorem InS.exists_affine (hs : 1 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g) :
    ∃ a b : ℤ, (∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b)) ∧
      ((a : ZMod (2 ^ s₀)) ≠ 0 ∨ (b : ZMod (2 ^ s₀)) ≠ 0) := by
  sorry

/-- **Rigidity outside a bad coset** (Proposition 8.2). -/
theorem InS.rigidity (hs : 4 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hn₀' : n₀ + 7 ≤ N) (A C : ZMod (2 ^ s₀))
    (h : ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + 7 → A * n + C ≠ 0 → g n = A * n + C) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → A * n + C ≠ 0 → g n = A * n + C := by
  sorry

/-- **Odd step determines the representation** (Proposition 8.3 with Lemma 8.1(iv)): if
`g ∈ S[N]` agrees with an affine function `A n + C` of odd slope wherever the latter is non-zero,
then `g = fq s₀ (a n + b)` on `{1, …, N}` with `a ≡ A` and `b ≡ C` modulo `q`. -/
theorem InS.exists_rep_of_odd (hs : 4 ≤ s₀) (hN : 2 ^ s₀ ≤ N) {g : ℕ → ZMod (2 ^ s₀)}
    (hg : InS s₀ N g) (A C : ZMod (2 ^ s₀)) (hA : Odd A.val)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ N → A * n + C ≠ 0 → g n = A * n + C) :
    ∃ a b : ℤ, (a : ZMod (2 ^ s₀)) = A ∧ (b : ZMod (2 ^ s₀)) = C ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b) := by
  sorry

end MathlibExt.Combinatorics.PeriodicTiling

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
public import Mathlib.RingTheory.Coprime.Lemmas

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

/-! ### Arithmetic in `ℤ/2^sℤ` -/

/-- The image of an odd integer in `ℤ/2^sℤ`, `s ≥ 1`, is not even. -/
theorem not_even_intCast_of_odd {s : ℕ} (hs : 1 ≤ s) {x : ℤ} (hx : Odd x) :
    ¬ Even (x : ZMod (2 ^ s)) := by
  rintro ⟨r, hr⟩
  have h2 : (2 : ℕ) ∣ 2 ^ s := dvd_pow_self 2 (by omega)
  have := congrArg (ZMod.castHom h2 (ZMod 2)) hr
  rw [map_add, map_intCast, CharTwo.add_self_eq_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at this
  exact Int.not_even_iff_odd.2 hx (even_iff_two_dvd.2 (by exact_mod_cast this))

/-- The image of an odd integer in `ℤ/2^sℤ`, `s ≥ 1`, is non-zero. -/
theorem intCast_ne_zero_of_odd {s : ℕ} (hs : 1 ≤ s) {x : ℤ} (hx : Odd x) :
    (x : ZMod (2 ^ s)) ≠ 0 := fun h => not_even_intCast_of_odd hs hx (h ▸ ⟨0, by simp⟩)

/-- An element of `ℤ/2^sℤ` killed by `2^j` with `j < s` is even. -/
theorem even_of_two_pow_mul_eq_zero {s j : ℕ} (hj : j < s) {A : ZMod (2 ^ s)}
    (h : 2 ^ j * A = 0) : Even A := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective A
  have h' : ((2 ^ j * m : ℤ) : ZMod (2 ^ s)) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h'
  have hsplit : ((2 ^ s : ℕ) : ℤ) = 2 ^ j * 2 ^ (s - j) := by
    push_cast; rw [← pow_add]; congr 1; omega
  rw [hsplit] at h'
  have hm : (2 : ℤ) ^ (s - j) ∣ m := (mul_dvd_mul_iff_left (by positivity)).1 h'
  obtain ⟨t, rfl⟩ := (dvd_pow_self (2 : ℤ) (by omega : s - j ≠ 0)).trans hm
  exact ⟨t, by push_cast; ring⟩

/-- Multiplication by (the image of) an odd integer is injective on `ℤ/2^sℤ`. -/
theorem eq_zero_of_odd_mul_eq_zero {s : ℕ} {a : ℤ} (ha : Odd a) {x : ZMod (2 ^ s)}
    (h : (a : ZMod (2 ^ s)) * x = 0) : x = 0 := by
  obtain ⟨m, rfl⟩ := ZMod.intCast_surjective x
  have h' : ((a * m : ℤ) : ZMod (2 ^ s)) = 0 := by push_cast; exact h
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h' ⊢
  have hc : IsCoprime ((2 ^ s : ℕ) : ℤ) a := by
    obtain ⟨k, rfl⟩ := ha
    push_cast
    exact IsCoprime.pow_left ⟨-k, 1, by ring⟩
  exact hc.dvd_of_dvd_mul_left h'

/-! ### The function `fq` -/

/-- The defining property of `fq`: if `q = 2^s₀` does not divide `m`, then
`fq s₀ (q^k m) = m mod q`. -/
theorem fq_pow_mul_eq (k : ℕ) {m : ℤ} (hm : (m : ZMod (2 ^ s₀)) ≠ 0) :
    fq s₀ ((2 ^ s₀ : ℤ) ^ k * m) = m := by
  have hm0 : m ≠ 0 := by rintro rfl; simp at hm
  have hndvd : ¬ (2 : ℤ) ^ s₀ ∣ m := by
    intro h; apply hm; rw [ZMod.intCast_zmod_eq_zero_iff_dvd]; exact_mod_cast h
  have hs : 0 < s₀ := by
    rcases Nat.eq_zero_or_pos s₀ with h | h
    · subst h; simp at hndvd
    · exact h
  have hq : ((2 : ℤ) ^ s₀) ^ k ≠ 0 := by positivity
  have hx : ((2 : ℤ) ^ s₀) ^ k * m ≠ 0 := mul_ne_zero hq hm0
  set v := padicValInt 2 (((2 : ℤ) ^ s₀) ^ k * m)
  have h1 : s₀ * k ≤ v := by
    have := (padicValInt_dvd_iff (p := 2) (s₀ * k) (((2 : ℤ) ^ s₀) ^ k * m)).1
      (by rw [pow_mul]; exact_mod_cast dvd_mul_right _ _)
    exact this.resolve_left hx
  have h2 : v < s₀ * (k + 1) := by
    by_contra hcon
    have := (padicValInt_dvd_iff (p := 2) (s₀ * (k + 1)) (((2 : ℤ) ^ s₀) ^ k * m)).2
      (Or.inr (by omega))
    rw [mul_add, mul_one, pow_add, pow_mul] at this
    push_cast at this
    exact hndvd ((mul_dvd_mul_iff_left hq).1 this)
  have hk : v / s₀ = k := by
    apply le_antisymm
    · exact Nat.lt_succ_iff.1 ((Nat.div_lt_iff_lt_mul hs).2 (by linarith))
    · exact (Nat.le_div_iff_mul_le hs).2 (by linarith)
  unfold fq
  simp only [hx, ↓reduceIte]
  simp only [v] at hk
  rw [hk, Int.mul_ediv_cancel_left _ hq]

/-- Every non-zero integer is `q^k m` with `q = 2^s₀` not dividing `m`. -/
theorem exists_pow_mul (hs : 1 ≤ s₀) {n : ℤ} (hn : n ≠ 0) :
    ∃ (k : ℕ) (m : ℤ), n = (2 ^ s₀ : ℤ) ^ k * m ∧ (m : ZMod (2 ^ s₀)) ≠ 0 := by
  suffices H : ∀ t : ℕ, ∀ n : ℤ, n.natAbs ≤ t → n ≠ 0 →
      ∃ (k : ℕ) (m : ℤ), n = (2 ^ s₀ : ℤ) ^ k * m ∧ (m : ZMod (2 ^ s₀)) ≠ 0 from
    H _ n le_rfl hn
  intro t
  induction t with
  | zero => intro n h hn; omega
  | succ t ih =>
    intro n h hn
    by_cases hc : (n : ZMod (2 ^ s₀)) = 0
    · rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hc
      obtain ⟨n', rfl⟩ := hc
      have hn' : n' ≠ 0 := by rintro rfl; simp at hn
      have hq : 2 ≤ (2 : ℤ) ^ s₀ := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ s₀ := pow_le_pow_right₀ (by norm_num) hs
      have hlt : n'.natAbs ≤ t := by
        rw [Int.natAbs_mul] at h
        have : 2 ≤ ((2 ^ s₀ : ℕ) : ℤ).natAbs := by push_cast; omega
        have : 0 < n'.natAbs := Int.natAbs_pos.2 hn'
        nlinarith
      obtain ⟨k, m, rfl, hm⟩ := ih n' hlt hn'
      exact ⟨k + 1, m, by push_cast; ring, hm⟩
    · exact ⟨0, n, by simp, hc⟩

/-- `fq s₀ n = n mod q` when `q = 2^s₀` does not divide `n` (Greenfeld–Tao, (7.3)). -/
theorem fq_eq_cast_of_cast_ne_zero {n : ℤ} (h : (n : ZMod (2 ^ s₀)) ≠ 0) :
    fq s₀ n = (n : ZMod (2 ^ s₀)) := by
  simpa using fq_pow_mul_eq (s₀ := s₀) 0 h

/-- `fq s₀ (q n) = fq s₀ n` for `q = 2^s₀` and every integer `n` (Greenfeld–Tao, (7.2)). -/
theorem fq_mul_pow (n : ℤ) : fq s₀ (2 ^ s₀ * n) = fq s₀ n := by
  rcases Nat.eq_zero_or_pos s₀ with hs | hs
  · subst hs; exact Subsingleton.elim (α := ZMod 1) _ _
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  obtain ⟨k, m, rfl, hm⟩ := exists_pow_mul hs hn
  rw [← mul_assoc, ← pow_succ', fq_pow_mul_eq _ hm, fq_pow_mul_eq _ hm]

/-- Multiplicativity `fq s₀ (a n) = a fq s₀ n` for odd `a` and non-zero `n`
(Greenfeld–Tao, (7.4)). -/
theorem fq_odd_mul (hs : 1 ≤ s₀) {a : ℤ} (ha : Odd a) {n : ℤ} (hn : n ≠ 0) :
    fq s₀ (a * n) = (a : ZMod (2 ^ s₀)) * fq s₀ n := by
  obtain ⟨k, m, rfl, hm⟩ := exists_pow_mul hs hn
  have ham : ((a * m : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := by
    push_cast; exact fun h => hm (eq_zero_of_odd_mul_eq_zero ha h)
  rw [mul_left_comm, fq_pow_mul_eq _ ham, fq_pow_mul_eq _ hm]; push_cast; rfl

/-- `fq s₀` takes values in the digit set `Σ = (ℤ/qℤ) \ {0}` (Greenfeld–Tao, Section 7.1). -/
theorem fq_ne_zero (hs : 1 ≤ s₀) (n : ℤ) : fq s₀ n ≠ 0 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simpa [fq] using intCast_ne_zero_of_odd (s := s₀) hs odd_one
  obtain ⟨k, m, rfl, hm⟩ := exists_pow_mul hs hn
  rw [fq_pow_mul_eq _ hm]; exact hm

/-- `fq s₀ 0 = 1`. -/
@[simp] theorem fq_zero : fq s₀ 0 = 1 := by simp [fq]

/-- Values of `fq s₀` at odd integers are odd. -/
theorem not_even_fq_of_odd (hs : 1 ≤ s₀) {m : ℤ} (hm : Odd m) : ¬ Even (fq s₀ m) := by
  rw [fq_eq_cast_of_cast_ne_zero (intCast_ne_zero_of_odd hs hm)]
  exact not_even_intCast_of_odd hs hm

/-- Adding a large power `q^R` does not change `fq s₀ x` when `|x| < q^R`. -/
theorem fq_add_pow_of_abs_lt (hs : 1 ≤ s₀) {x : ℤ} {R : ℕ} (hx : |x| < (2 ^ s₀ : ℤ) ^ R) :
    fq s₀ (x + (2 ^ s₀ : ℤ) ^ R) = fq s₀ x := by
  have h1 : ((1 : ℤ) : ZMod (2 ^ s₀)) ≠ 0 := intCast_ne_zero_of_odd hs odd_one
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using fq_pow_mul_eq (s₀ := s₀) R h1
  obtain ⟨k, m, rfl, hm⟩ := exists_pow_mul hs hx0
  have hq1 : (1 : ℤ) < 2 ^ s₀ := one_lt_pow₀ (by norm_num) (by omega)
  have hkR : k < R := by
    have hm0 : 1 ≤ |m| := Int.one_le_abs (by rintro rfl; simp at hm)
    have : ((2 : ℤ) ^ s₀) ^ k < ((2 : ℤ) ^ s₀) ^ R := by
      rw [abs_mul, abs_of_pos (by positivity)] at hx
      nlinarith [pow_pos (by positivity : (0 : ℤ) < 2 ^ s₀) k]
    exact (pow_lt_pow_iff_right₀ hq1).1 this
  have hsplit : ((2 : ℤ) ^ s₀) ^ k * m + ((2 : ℤ) ^ s₀) ^ R =
      ((2 : ℤ) ^ s₀) ^ k * (m + 2 ^ s₀ * ((2 : ℤ) ^ s₀) ^ (R - k - 1)) := by
    rw [mul_add, ← mul_assoc, ← pow_succ, ← pow_add]; congr 2; omega
  have hcast : ((m + 2 ^ s₀ * ((2 : ℤ) ^ s₀) ^ (R - k - 1) : ℤ) : ZMod (2 ^ s₀)) = m := by
    have : ((2 : ZMod (2 ^ s₀))) ^ s₀ = 0 := by exact_mod_cast ZMod.natCast_self (2 ^ s₀)
    push_cast; rw [this]; ring
  rw [hsplit, fq_pow_mul_eq _ (by rwa [hcast]), fq_pow_mul_eq _ hm, hcast]

/-! ### Sudoku solutions -/

/-- The standard Sudoku solution `F (n, m) = fq s₀ m` (Example 7.5). -/
theorem isSudoku_standard : IsSudoku s₀ N (fun _ m => fq s₀ m) := by
  intro i j
  exact ⟨j, i, 1, odd_one, fun n _ _ => by simp⟩

/-- The standard Sudoku solution `F (n, m) = fq s₀ m` has good columns (Example 7.5): every
column agrees with the identity permutation of `ℤ/qℤ` away from its zero. -/
theorem hasGoodColumns_standard : HasGoodColumns s₀ N (fun _ m => fq s₀ m) :=
  fun _ _ _ => ⟨Equiv.refl _, fun _ hm => fq_eq_cast_of_cast_ne_zero hm⟩

/-- **Affine invariance** (Proposition 7.7(i)). -/
theorem IsSudoku.affine {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) (a b c : ℤ) :
    IsSudoku s₀ N (fun n m => F n (a * m + b * n + c)) := by
  intro i j
  obtain ⟨a', b', c', hc, h⟩ := hF (a * i + c) (a * j + b)
  refine ⟨a', b', c', hc, fun n h1 h2 => ?_⟩
  change F n (a * (j * n + i) + b * n + c) = _
  rw [show a * (j * (n : ℤ) + i) + b * n + c = (a * j + b) * n + (a * i + c) by ring]
  exact h n h1 h2

/-- **Homogeneity** (Proposition 7.7(iii)). -/
theorem IsSudoku.mul_odd (hs : 1 ≤ s₀) {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    {c : ℤ} (hc : Odd c) : IsSudoku s₀ N (fun n m => (c : ZMod (2 ^ s₀)) * F n m) := by
  clear hs
  intro i j
  obtain ⟨a, b, c', hc', h⟩ := hF i j
  refine ⟨a, b, c * c', hc.mul hc', fun n h1 h2 => ?_⟩
  have := h n h1 h2
  simp only at this ⊢
  rw [this]
  push_cast
  ring

end MathlibExt.Combinatorics.PeriodicTiling

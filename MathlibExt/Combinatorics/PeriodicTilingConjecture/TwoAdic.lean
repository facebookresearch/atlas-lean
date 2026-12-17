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
public import Mathlib.Tactic.LinearCombination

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

/-- **Affine invariance** (Proposition 7.7(i)): if `F` is a Sudoku solution, then so is
`(n, m) ↦ F (n, a m + b n + c)` for all integers `a, b, c`. -/
theorem IsSudoku.affine {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F) (a b c : ℤ) :
    IsSudoku s₀ N (fun n m => F n (a * m + b * n + c)) := by
  intro i j
  obtain ⟨a', b', c', hc, h⟩ := hF (a * i + c) (a * j + b)
  refine ⟨a', b', c', hc, fun n h1 h2 => ?_⟩
  change F n (a * (j * n + i) + b * n + c) = _
  rw [show a * (j * (n : ℤ) + i) + b * n + c = (a * j + b) * n + (a * i + c) by ring]
  exact h n h1 h2

/-- **Homogeneity** (Proposition 7.7(iii)): if `F` is a Sudoku solution and `c` is an odd
integer, then `c F` is a Sudoku solution. -/
theorem IsSudoku.mul_odd {F : ℕ → ℤ → ZMod (2 ^ s₀)} (hF : IsSudoku s₀ N F)
    {c : ℤ} (hc : Odd c) : IsSudoku s₀ N (fun n m => (c : ZMod (2 ^ s₀)) * F n m) := by
  intro i j
  obtain ⟨a, b, c', hc', h⟩ := hF i j
  refine ⟨a, b, c * c', hc.mul hc', fun n h1 h2 => ?_⟩
  have := h n h1 h2
  simp only at this ⊢
  rw [this]
  push_cast
  ring


/-! ### Statistics of a 2-adic function (Section 8) -/

/-- Descent step of Lemma 8.1: a representation `fq s₀ (a n + b)` that does not vanish on
`{1, …, N}` can be replaced by one whose coefficients are not both divisible by `q`. -/
private theorem exists_rep_not_both_dvd (hs : 1 ≤ s₀) (hN : 1 ≤ N) :
    ∀ t : ℕ, ∀ a b : ℤ, (a + b).natAbs ≤ t → (∀ n : ℕ, 1 ≤ n → n ≤ N → a * n + b ≠ 0) →
      ∃ a' b' : ℤ, (∀ n : ℕ, 1 ≤ n → n ≤ N → fq s₀ (a * n + b) = fq s₀ (a' * n + b')) ∧
        ((a' : ZMod (2 ^ s₀)) ≠ 0 ∨ (b' : ZMod (2 ^ s₀)) ≠ 0) := by
  intro t
  induction t with
  | zero =>
    intro a b h hne
    exact absurd (by simpa using h : a * ((1 : ℕ) : ℤ) + b = 0) (hne 1 le_rfl hN)
  | succ t ih =>
    intro a b h hne
    by_cases hab : (a : ZMod (2 ^ s₀)) = 0 ∧ (b : ZMod (2 ^ s₀)) = 0
    · obtain ⟨⟨a₁, rfl⟩, ⟨b₁, rfl⟩⟩ := hab.imp (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      have h1 : a₁ + b₁ ≠ 0 := by
        intro h0; apply hne 1 le_rfl hN; push_cast; linear_combination (2 ^ s₀ : ℤ) * h0
      have hlt : (a₁ + b₁).natAbs ≤ t := by
        have e : (↑(2 ^ s₀ : ℕ) * a₁ + ↑(2 ^ s₀ : ℕ) * b₁ : ℤ) = 2 ^ s₀ * (a₁ + b₁) := by
          push_cast; ring
        rw [e, Int.natAbs_mul] at h
        have : 2 ≤ ((2 : ℤ) ^ s₀).natAbs := by
          have : (2 : ℤ) ≤ 2 ^ s₀ := by
            calc (2 : ℤ) = 2 ^ 1 := by norm_num
              _ ≤ 2 ^ s₀ := pow_le_pow_right₀ (by norm_num) hs
          omega
        have : 0 < (a₁ + b₁).natAbs := Int.natAbs_pos.2 h1
        nlinarith
      have hne' : ∀ n : ℕ, 1 ≤ n → n ≤ N → a₁ * n + b₁ ≠ 0 := by
        intro n h1 h2 h0; apply hne n h1 h2; linear_combination (↑(2 ^ s₀ : ℕ) : ℤ) * h0
      obtain ⟨a', b', h', hab'⟩ := ih a₁ b₁ hlt hne'
      refine ⟨a', b', fun n h1 h2 => ?_, hab'⟩
      rw [← h' n h1 h2, ← fq_mul_pow (s₀ := s₀) (a₁ * n + b₁)]
      congr 1
      push_cast
      ring
    · exact ⟨a, b, fun _ _ _ => rfl, not_and_or.1 hab⟩

/-- **Affine representation** (Lemma 8.1): for `s₀ ≥ 1`, an element `g` of `S[N]` is
`fq s₀ (a n + b)` on `{1, …, N}` for some integers `a, b` that are not both divisible by `q`, so
that the affine function `n ↦ a n + b mod q` is not identically zero. -/
theorem InS.exists_affine (hs : 1 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g) :
    ∃ a b : ℤ, (∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b)) ∧
      ((a : ZMod (2 ^ s₀)) ≠ 0 ∨ (b : ZMod (2 ^ s₀)) ≠ 0) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have h1 := intCast_ne_zero_of_odd (s := s₀) hs odd_one
    exact ⟨0, 1, fun n h1 h2 => by omega, Or.inr (by exact_mod_cast h1)⟩
  obtain ⟨a, b, c, hc, h⟩ := hg
  set R : ℕ := (|a| * N + |b|).toNat
  have hR : |a| * N + |b| < (2 ^ s₀ : ℤ) ^ R := by
    have h1 : |a| * N + |b| ≤ R := Int.self_le_toNat _
    have h2 : (R : ℤ) < 2 ^ R := by exact_mod_cast Nat.lt_two_pow_self
    have h3 : (2 : ℤ) ^ R ≤ (2 ^ s₀ : ℤ) ^ R := by
      apply pow_le_pow_left₀ (by norm_num)
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ s₀ := pow_le_pow_right₀ (by norm_num) hs
    linarith
  have habs : ∀ n : ℕ, n ≤ N → |a * n + b| < (2 ^ s₀ : ℤ) ^ R := by
    intro n hn
    calc |a * n + b| ≤ |a * n| + |b| := abs_add_le _ _
      _ = |a| * n + |b| := by rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ n)]
      _ ≤ |a| * N + |b| := by gcongr
      _ < _ := hR
  have hne : ∀ n : ℕ, 1 ≤ n → n ≤ N →
      (c * a) * n + c * (b + (2 ^ s₀ : ℤ) ^ R) ≠ 0 := by
    intro n _ h2 h0
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have : a * n + b + (2 ^ s₀ : ℤ) ^ R = 0 := by
      have : c * (a * n + b + (2 ^ s₀ : ℤ) ^ R) = 0 := by linear_combination h0
      exact (mul_eq_zero.1 this).resolve_left hc0
    have := habs n h2
    rw [abs_lt] at this
    linarith
  obtain ⟨a', b', h', hab'⟩ := exists_rep_not_both_dvd hs hN _ _ _ le_rfl hne
  refine ⟨a', b', fun n h1 h2 => ?_, hab'⟩
  have hx : a * n + b + (2 ^ s₀ : ℤ) ^ R ≠ 0 := by
    intro h0; apply hne n h1 h2; linear_combination c * h0
  rw [← h' n h1 h2, h n h1 h2, ← fq_add_pow_of_abs_lt hs (habs n h2),
    ← fq_odd_mul hs hc hx]
  congr 1
  ring

/-- The parity obstruction used in Propositions 8.2 and 8.3: if `g = fq s₀ (a n + b)` on
`{1, …, N}`, the affine function `a n + b` vanishes mod `q` at `c`, and `2k a` is an odd
multiple of `q`, then `g c` and `g (c + 2k)` are not both even. -/
theorem not_even_and_even_of_rep (hs : 1 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} {a b : ℤ}
    (hg : ∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b)) {c k : ℕ} (hc : 1 ≤ c)
    (hck : c + 2 * k ≤ N) (h0 : ((a * c + b : ℤ) : ZMod (2 ^ s₀)) = 0)
    (h2 : ((2 * k * a : ℤ) : ZMod (2 ^ s₀)) = 0) (h1 : ((k * a : ℤ) : ZMod (2 ^ s₀)) ≠ 0) :
    ¬ (Even (g c) ∧ Even (g (c + 2 * k))) := by
  rintro ⟨e1, e2⟩
  rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0 h2
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd] at h1
  obtain ⟨m, hm⟩ := h0
  obtain ⟨t, ht⟩ := h2
  have hto : Odd t := by
    rcases Int.even_or_odd t with ⟨u, rfl⟩ | h
    · exact absurd ⟨u, by linarith⟩ h1
    · exact h
  push_cast at hm ht
  have g1 : g c = fq s₀ m := by rw [hg c hc (by omega), hm, fq_mul_pow]
  have g2 : g (c + 2 * k) = fq s₀ (m + t) := by
    rw [hg _ (by omega) hck, ← fq_mul_pow (s₀ := s₀) (m + t)]
    congr 1
    push_cast
    linear_combination hm + ht
  rcases Int.even_or_odd m with hme | hmo
  · exact not_even_fq_of_odd hs (hme.add_odd hto) (g2 ▸ e2)
  · exact not_even_fq_of_odd hs hmo (g1 ▸ e1)

/-! #### Affine functions on `ℕ` with values in `ℤ/2^sℤ` -/

section Affine

variable {s : ℕ} {γ : ℕ → ZMod (2 ^ s)} {S : ZMod (2 ^ s)}

private theorem aff_sub (hγ : ∀ x y : ℕ, γ x = γ y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * S)
    (x y : ℕ) (d : ℤ) (h : (x : ℤ) - y = d) : γ x = γ y + (d : ZMod (2 ^ s)) * S := by
  rw [hγ x y, h]

private theorem intCast_mul_of_two_mul (h2 : 2 * S = 0) {t : ℤ} :
    (Even t → (t : ZMod (2 ^ s)) * S = 0) ∧ (Odd t → (t : ZMod (2 ^ s)) * S = S) := by
  constructor
  · rintro ⟨u, rfl⟩; push_cast; linear_combination (u : ZMod (2 ^ s)) * h2
  · rintro ⟨u, rfl⟩; push_cast; linear_combination (u : ZMod (2 ^ s)) * h2

private theorem aff_even (hγ : ∀ x y : ℕ, γ x = γ y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * S)
    (h2 : 2 * S = 0) {x y : ℕ} (he : ((x : ℤ) - y) % 2 = 0) : γ x = γ y := by
  rw [hγ x y, (intCast_mul_of_two_mul h2).1 (Int.even_iff.2 he), add_zero]

private theorem aff_odd (hγ : ∀ x y : ℕ, γ x = γ y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * S)
    (h2 : 2 * S = 0) {x y : ℕ} (ho : ((x : ℤ) - y) % 2 = 1) : γ x = γ y + S := by
  rw [hγ x y, (intCast_mul_of_two_mul h2).2 (Int.odd_iff.2 ho)]

/-- A non-identically-zero affine function has all its zeros in one parity class. -/
private theorem aff_zero_parity
    (hγ : ∀ x y : ℕ, γ x = γ y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * S)
    {x y : ℕ} (hx : γ x = 0) (hy : γ y = 0) (ho : ((x : ℤ) - y) % 2 = 1) (z : ℕ) : γ z = 0 := by
  have hS : S = 0 := eq_zero_of_odd_mul_eq_zero (Int.odd_iff.2 ho)
    (by have := hγ x y; rw [hx, hy, zero_add] at this; exact this.symm)
  rw [hγ z x, hx, hS]; simp

/-- Two affine functions agreeing at two points of different parity are equal. -/
private theorem aff_agree {α β : ℕ → ZMod (2 ^ s)} {A a : ZMod (2 ^ s)}
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A)
    (hβ : ∀ x y : ℕ, β x = β y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * a)
    {x y : ℕ} (hx : α x = β x) (hy : α y = β y) (ho : ((x : ℤ) - y) % 2 = 1) (z : ℕ) :
    α z = β z := by
  have h1 := hα x y
  have h2 := hβ x y
  have : (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * (A - a) = 0 := by
    linear_combination -h1 + h2 + hx - hy
  have hA := eq_zero_of_odd_mul_eq_zero (Int.odd_iff.2 ho) this
  rw [hα z x, hβ z x, hx, sub_eq_zero.1 hA]

/-- If an affine function vanishes on one point of each of the pairs `{r, r+2}`, `{r+2, r+4}`,
`{r+4, r+6}`, then it vanishes at `c` and `c + 4` for `c = r` or `c = r + 2`. -/
private theorem aff_two_zeros
    (hγ : ∀ x y : ℕ, γ x = γ y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * S) {r : ℕ}
    (h0 : γ r = 0 ∨ γ (r + 2) = 0) (h1 : γ (r + 2) = 0 ∨ γ (r + 4) = 0)
    (h2 : γ (r + 4) = 0 ∨ γ (r + 6) = 0) :
    ∃ c, (c = r ∨ c = r + 2) ∧ γ c = 0 ∧ γ (c + 4) = 0 := by
  by_cases h : γ r = 0 ∧ γ (r + 4) = 0
  · exact ⟨r, Or.inl rfl, h⟩
  have hr2 : γ (r + 2) = 0 := by
    by_contra h'; exact h ⟨h0.resolve_right h', h1.resolve_left h'⟩
  refine ⟨r + 2, Or.inr rfl, hr2, ?_⟩
  change γ (r + 6) = 0
  by_contra h6
  have h4 := h2.resolve_right h6
  have e1 := aff_sub hγ (r + 4) (r + 2) 2 (by push_cast; ring)
  have e2 := aff_sub hγ (r + 6) (r + 4) 2 (by push_cast; ring)
  rw [h4, hr2] at e1
  rw [h4] at e2
  exact h6 (by rw [e2]; linear_combination -e1)

end Affine


/-! #### Rigidity (Proposition 8.2) -/

/-- The data extracted from `g ∈ S[N]` by Lemma 8.1 that the rigidity arguments of Section 8
use: the associated affine function `β` of slope `a` (not identically zero), the agreement of
`g` with `β` off its zeros, and the parity obstruction inside the bad coset. -/
private structure RepData (s N : ℕ) (g β : ℕ → ZMod (2 ^ s)) (a : ZMod (2 ^ s)) : Prop where
  hs : 3 ≤ s
  hβ : ∀ x y : ℕ, β x = β y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * a
  hβnz : ∃ z, β z ≠ 0
  hgβ : ∀ n, 1 ≤ n → n ≤ N → β n ≠ 0 → g n = β n
  hPL : ∀ c k : ℕ, 1 ≤ c → c + 2 * k ≤ N → β c = 0 → 2 * (k : ZMod (2 ^ s)) * a = 0 →
    (k : ZMod (2 ^ s)) * a ≠ 0 → Even (g c) → Even (g (c + 2 * k)) → False

private theorem InS.repData (hs : 3 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g) :
    ∃ a b : ℤ, (∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b)) ∧
      RepData s₀ N g (fun n => (a : ZMod (2 ^ s₀)) * n + b) a := by
  obtain ⟨a, b, hrep, hab⟩ := hg.exists_affine (by omega)
  refine ⟨a, b, hrep, hs, fun x y => by push_cast; ring, ?_, fun n h1 h2 hn => ?_, ?_⟩
  · by_cases hb : (b : ZMod (2 ^ s₀)) = 0
    · exact ⟨1, by simpa [hb] using hab.resolve_right (not_not.2 hb)⟩
    · exact ⟨0, by simpa using hb⟩
  · rw [hrep n h1 h2, fq_eq_cast_of_cast_ne_zero (by push_cast; exact hn)]
    push_cast; rfl
  · intro c k h1 h2 h0 h2a hka e1 e2
    exact not_even_and_even_of_rep (by omega) hrep h1 h2 (by push_cast; exact h0)
      (by push_cast; exact h2a) (by push_cast; exact hka) ⟨e1, e2⟩

section Rigidity

variable {s N : ℕ} {g α β : ℕ → ZMod (2 ^ s)} {A a : ZMod (2 ^ s)}

private theorem RepData.a_ne_zero (D : RepData s N g β a) {c : ℕ} (hc : β c = 0) : a ≠ 0 := by
  intro ha; obtain ⟨z, hz⟩ := D.hβnz; apply hz; rw [D.hβ z c, hc, ha]; simp

/-- Two zeros of `β` at distance `4` force an odd value of `g` at `c`, `c + 2` or `c + 4`. -/
private theorem RepData.two_zeros (D : RepData s N g β a) {c : ℕ} (hc1 : 1 ≤ c)
    (hc4 : c + 4 ≤ N) (h0 : β c = 0) (h4 : β (c + 4) = 0) (e0 : Even (g c))
    (e2 : Even (g (c + 2))) (e4 : Even (g (c + 4))) : False := by
  have r4 := aff_sub D.hβ (c + 4) c 4 (by push_cast; ring)
  push_cast at r4
  rw [h0, h4, zero_add] at r4
  by_cases h2a : 2 * a = 0
  · exact D.hPL c 1 hc1 (by omega) h0 (by simpa using h2a) (by simpa using D.a_ne_zero h0) e0
      (by simpa using e2)
  · exact D.hPL c 2 hc1 (by omega) h0 (by push_cast; linear_combination -r4)
      (by exact_mod_cast h2a) e0 (by simpa using e4)

/-- Case "`Γ` is a coset of `2ℤ`" in the proof of Proposition 8.2: the affine function `α`
vanishes on the parity class of `p`. -/
private theorem RepData.case_alpha (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) {p r n : ℕ}
    (hrp : ((r : ℤ) - p) % 2 = 1) (hr1 : 1 ≤ r) (hrN : r + 6 ≤ N)
    (hgα : ∀ x, r ≤ x → x ≤ r + 6 → α x ≠ 0 → g x = α x)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hαn : α n ≠ 0) (h2A : 2 * A = 0) (hαp : α p = 0) :
    g n = α n := by
  have hodd : ∀ x : ℕ, ((x : ℤ) - p) % 2 = 1 → α x = A := fun x hx => by
    rw [aff_odd hα h2A hx, hαp, zero_add]
  have hnp : ((n : ℤ) - p) % 2 = 1 := by
    by_contra h
    exact hαn (by rw [aff_even hα h2A (x := n) (y := p) (by omega), hαp])
  have hαn' : α n = A := hodd n hnp
  have hA0 : A ≠ 0 := hαn' ▸ hαn
  have hgr : ∀ x, r ≤ x → x ≤ r + 6 → ((x : ℤ) - p) % 2 = 1 → g x = A := fun x h1 h2 h3 => by
    rw [hgα x h1 h2 (by rw [hodd x h3]; exact hA0), hodd x h3]
  by_cases hsub : (β r = 0 ∨ β (r + 2) = 0) ∧ (β (r + 2) = 0 ∨ β (r + 4) = 0) ∧
      (β (r + 4) = 0 ∨ β (r + 6) = 0)
  · obtain ⟨c, hc, hc0, hc4⟩ := aff_two_zeros D.hβ hsub.1 hsub.2.1 hsub.2.2
    have hAe : Even A :=
      even_of_two_pow_mul_eq_zero (j := 1) (by have := D.hs; omega) (by simpa using h2A)
    exact (D.two_zeros (c := c) (by omega) (by omega) hc0 hc4
      (by rw [hgr c (by omega) (by omega) (by omega)]; exact hAe)
      (by rw [hgr (c + 2) (by omega) (by omega) (by omega)]; exact hAe)
      (by rw [hgr (c + 4) (by omega) (by omega) (by omega)]; exact hAe)).elim
  · have key : ∀ x y : ℕ, (y : ℤ) = x + 2 → ((x : ℤ) - r) % 2 = 0 → r ≤ x → y ≤ r + 6 →
        β x ≠ 0 → β y ≠ 0 →
        g n = α n := by
      intro x y hy hxr h1 h2 hx hy0
      have e1 : β x = A := by
        rw [← D.hgβ x (by omega) (by omega) hx, hgr x h1 (by omega) (by omega)]
      have e2 : β y = A := by
        rw [← D.hgβ y (by omega) (by omega) hy0, hgr y (by omega) h2 (by omega)]
      have r2 := aff_sub D.hβ y x 2 (by omega)
      push_cast at r2
      rw [e1, e2] at r2
      have h2a : 2 * a = 0 := by linear_combination -r2
      have hβn : β n = A := by rw [aff_even D.hβ h2a (by omega : ((n : ℤ) - x) % 2 = 0), e1]
      rw [D.hgβ n hn1 hnN (by rw [hβn]; exact hA0), hβn, hαn']
    simp only [not_and_or, not_or] at hsub
    rcases hsub with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact key r (r + 2) (by push_cast; ring) (by simp) le_rfl (by omega) h h'
    · exact key (r + 2) (r + 4) (by push_cast; ring) (by push_cast; omega) (by omega) (by omega)
        h h'
    · exact key (r + 4) (r + 6) (by push_cast; ring) (by push_cast; omega) (by omega) le_rfl h h'

/-- Case "`Γ_g` is a coset of `2ℤ`" in the proof of Proposition 8.2: `β` vanishes on the parity
class of `p` (and `α` does not); this case is contradictory. -/
private theorem RepData.case_beta (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) {p r n : ℕ}
    (hrp : ((r : ℤ) - p) % 2 = 1) (hp1 : 1 ≤ p) (hpN : p + 2 ≤ N) (hr1 : 1 ≤ r)
    (hrN : r + 6 ≤ N)
    (hgα : ∀ x, (p ≤ x ∧ x ≤ p + 2 ∨ r ≤ x ∧ x ≤ r + 6) → α x ≠ 0 → g x = α x)
    (hαn : α n ≠ 0) (hna : ¬ (2 * A = 0 ∧ α p = 0)) (h2a : 2 * a = 0) (hβp : β p = 0) :
    False := by
  have ha := D.a_ne_zero hβp
  have hs := D.hs
  have hβr : ∀ x : ℕ, ((x : ℤ) - p) % 2 = 1 → β x = a := fun x hx => by
    rw [aff_odd D.hβ h2a hx, hβp, zero_add]
  have hgr : ∀ x, r ≤ x → x ≤ r + 6 → ((x : ℤ) - p) % 2 = 1 → g x = a := fun x h1 h2 h3 => by
    rw [D.hgβ x (by omega) (by omega) (by rw [hβr x h3]; exact ha), hβr x h3]
  have hae : Even a := even_of_two_pow_mul_eq_zero (j := 1) (by omega) (by simpa using h2a)
  have hfinal : Even (g p) → Even (g (p + 2)) → False := fun e0 e2 =>
    D.hPL p 1 hp1 (by omega) hβp (by simpa using h2a) (by simpa using ha) e0 (by simpa using e2)
  by_cases hsub : (α r = 0 ∨ α (r + 2) = 0) ∧ (α (r + 2) = 0 ∨ α (r + 4) = 0) ∧
      (α (r + 4) = 0 ∨ α (r + 6) = 0)
  · obtain ⟨c, hc, hc0, hc4⟩ := aff_two_zeros hα hsub.1 hsub.2.1 hsub.2.2
    have r4 := aff_sub hα (c + 4) c 4 (by push_cast; ring)
    push_cast at r4
    rw [hc0, hc4, zero_add] at r4
    have hAe : Even A := even_of_two_pow_mul_eq_zero (j := 2) (by omega)
      (by linear_combination -r4)
    have hp0 : ∀ x : ℕ, ((x : ℤ) - p) % 2 = 0 → α x ≠ 0 ∧ Even (α x) := by
      intro x hx
      refine ⟨fun h => hαn (aff_zero_parity hα hc0 h (by omega) n), ?_⟩
      rw [hα x c, hc0, zero_add]
      exact hAe.mul_left _
    obtain ⟨h0, e0⟩ := hp0 p (by simp)
    obtain ⟨h2, e2⟩ := hp0 (p + 2) (by push_cast; omega)
    exact hfinal (by rw [hgα p (Or.inl ⟨le_rfl, by omega⟩) h0]; exact e0)
      (by rw [hgα (p + 2) (Or.inl ⟨by omega, le_rfl⟩) h2]; exact e2)
  · have key : ∀ x y : ℕ, (y : ℤ) = x + 2 → ((x : ℤ) - r) % 2 = 0 → r ≤ x → y ≤ r + 6 →
        α x ≠ 0 → α y ≠ 0 →
        False := by
      intro x y hy hxr h1 h2 hx hy0
      have e1 : α x = a := by
        rw [← hgα x (Or.inr ⟨h1, by omega⟩) hx, hgr x h1 (by omega) (by omega)]
      have e2 : α y = a := by
        rw [← hgα y (Or.inr ⟨by omega, h2⟩) hy0, hgr y (by omega) h2 (by omega)]
      have r2 := aff_sub hα y x 2 (by omega)
      push_cast at r2
      rw [e1, e2] at r2
      have h2A : 2 * A = 0 := by linear_combination -r2
      have hαp : α p ≠ 0 := fun h => hna ⟨h2A, h⟩
      have hval : α p = a + A := by rw [aff_odd hα h2A (by omega : ((p : ℤ) - x) % 2 = 1), e1]
      have hαp2 : α (p + 2) = α p := aff_even hα h2A (by push_cast; omega)
      have hAe : Even A := even_of_two_pow_mul_eq_zero (j := 1) (by omega) (by simpa using h2A)
      exact hfinal (by rw [hgα p (Or.inl ⟨le_rfl, by omega⟩) hαp, hval]; exact hae.add hAe)
        (by rw [hgα (p + 2) (Or.inl ⟨by omega, le_rfl⟩) (hαp2 ▸ hαp), hαp2, hval]
            exact hae.add hAe)
    simp only [not_and_or, not_or] at hsub
    rcases hsub with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
    · exact key r (r + 2) (by push_cast; ring) (by simp) le_rfl (by omega) h h'
    · exact key (r + 2) (r + 4) (by push_cast; ring) (by push_cast; omega) (by omega) (by omega)
        h h'
    · exact key (r + 4) (r + 6) (by push_cast; ring) (by push_cast; omega) (by omega) le_rfl h h'

/-- Case "`Γ_g = 4ℤ + c`, `Γ = 4ℤ + c + 2`" in the proof of Proposition 8.2 (contradictory). -/
private theorem RepData.case_mixed (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) {c : ℕ}
    (hc1 : 1 ≤ c) (hcN : c + 4 ≤ N)
    (hgα : ∀ x, c ≤ x → x ≤ c + 4 → α x ≠ 0 → g x = α x)
    (hb0 : β c = 0) (hb2 : β (c + 2) ≠ 0) (hb4 : β (c + 4) = 0)
    (ha0 : α c ≠ 0) (ha2 : α (c + 2) = 0) (ha4 : α (c + 4) ≠ 0) : False := by
  have r2 := aff_sub D.hβ (c + 2) c 2 (by push_cast; ring)
  have r4 := aff_sub D.hβ (c + 4) c 4 (by push_cast; ring)
  have s2 := aff_sub hα (c + 2) c 2 (by push_cast; ring)
  have s4 := aff_sub hα (c + 4) (c + 2) 2 (by push_cast; ring)
  push_cast at r2 r4 s2 s4
  rw [hb0, zero_add] at r2 r4
  rw [hb4] at r4
  rw [ha2] at s2 s4
  refine D.hPL c 2 hc1 (by omega) hb0 (by push_cast; linear_combination -r4)
    (by push_cast; rw [← r2]; exact hb2) ?_ ?_
  · rw [hgα c le_rfl (by omega) ha0]; exact ⟨-A, by linear_combination -s2⟩
  · rw [show c + 2 * 2 = c + 4 by omega, hgα (c + 4) (by omega) le_rfl ha4]
    exact ⟨A, by linear_combination s4⟩

/-- One parity class `{p, p + 2, p + 4, p + 6}` of the window lies in the union of the zero sets
of `α` and of `β`: the case analysis of the proof of Proposition 8.2. -/
private theorem RepData.covered (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) {p r n : ℕ}
    (hrp : ((r : ℤ) - p) % 2 = 1) (hp1 : 1 ≤ p) (hpN : p + 6 ≤ N) (hr1 : 1 ≤ r)
    (hrN : r + 6 ≤ N)
    (hgα : ∀ x, (p ≤ x ∧ x ≤ p + 6 ∨ r ≤ x ∧ x ≤ r + 6) → α x ≠ 0 → g x = α x)
    (hn1 : 1 ≤ n) (hnN : n ≤ N) (hαn : α n ≠ 0)
    (h0 : α p = 0 ∨ β p = 0) (h1 : α (p + 2) = 0 ∨ β (p + 2) = 0)
    (h2 : α (p + 4) = 0 ∨ β (p + 4) = 0) (h3 : α (p + 6) = 0 ∨ β (p + 6) = 0) :
    g n = α n := by
  by_cases hA : 2 * A = 0 ∧ α p = 0
  · exact D.case_alpha hα hrp hr1 hrN (fun x h1 h2 => hgα x (Or.inr ⟨h1, h2⟩)) hn1 hnN hαn
      hA.1 hA.2
  by_cases hB : 2 * a = 0 ∧ β p = 0
  · exact (D.case_beta hα hrp hp1 (by omega) hr1 hrN
      (fun x h => hgα x (by omega)) hαn hA hB.1 hB.2).elim
  -- No two consecutive zeros of `α` (resp. `β`) in the class of `p`.
  have ncA : ∀ x y : ℕ, (y : ℤ) = x + 2 → ((x : ℤ) - p) % 2 = 0 → ¬ (α x = 0 ∧ α y = 0) := by
    rintro x y hy hx ⟨hx0, hy0⟩
    have r2 := aff_sub hα y x 2 (by omega)
    push_cast at r2
    rw [hx0, hy0, zero_add] at r2
    have h2A : 2 * A = 0 := by linear_combination -r2
    exact hA ⟨h2A, by rw [aff_even hα h2A (by omega : ((p : ℤ) - x) % 2 = 0), hx0]⟩
  have ncB : ∀ x y : ℕ, (y : ℤ) = x + 2 → ((x : ℤ) - p) % 2 = 0 → ¬ (β x = 0 ∧ β y = 0) := by
    rintro x y hy hx ⟨hx0, hy0⟩
    have r2 := aff_sub D.hβ y x 2 (by omega)
    push_cast at r2
    rw [hx0, hy0, zero_add] at r2
    have h2a : 2 * a = 0 := by linear_combination -r2
    exact hB ⟨h2a, by rw [aff_even D.hβ h2a (by omega : ((p : ℤ) - x) % 2 = 0), hx0]⟩
  have a01 := ncA p (p + 2) (by push_cast; ring) (by simp)
  have a12 := ncA (p + 2) (p + 4) (by push_cast; ring) (by push_cast; omega)
  have a23 := ncA (p + 4) (p + 6) (by push_cast; ring) (by push_cast; omega)
  have b01 := ncB p (p + 2) (by push_cast; ring) (by simp)
  have b12 := ncB (p + 2) (p + 4) (by push_cast; ring) (by push_cast; omega)
  have b23 := ncB (p + 4) (p + 6) (by push_cast; ring) (by push_cast; omega)
  have hpat : (β p = 0 ∧ β (p + 2) ≠ 0 ∧ β (p + 4) = 0 ∧ α p ≠ 0 ∧ α (p + 2) = 0 ∧
      α (p + 4) ≠ 0) ∨ (β (p + 2) = 0 ∧ β (p + 4) ≠ 0 ∧ β (p + 6) = 0 ∧ α (p + 2) ≠ 0 ∧
      α (p + 4) = 0 ∧ α (p + 6) ≠ 0) := by
    rcases h0 with ha0 | hb0
    · have ha2 : α (p + 2) ≠ 0 := fun h => a01 ⟨ha0, h⟩
      have hb2 := h1.resolve_left ha2
      have hb4 : β (p + 4) ≠ 0 := fun h => b12 ⟨hb2, h⟩
      have ha4 := h2.resolve_right hb4
      have ha6 : α (p + 6) ≠ 0 := fun h => a23 ⟨ha4, h⟩
      exact Or.inr ⟨hb2, hb4, h3.resolve_left ha6, ha2, ha4, ha6⟩
    · have hb2 : β (p + 2) ≠ 0 := fun h => b01 ⟨hb0, h⟩
      have ha2 := h1.resolve_right hb2
      have ha4 : α (p + 4) ≠ 0 := fun h => a12 ⟨ha2, h⟩
      exact Or.inl ⟨hb0, hb2, h2.resolve_left ha4, fun h => a01 ⟨h, ha2⟩, ha2, ha4⟩
  rcases hpat with ⟨hb0, hb2, hb4, ha0, ha2, ha4⟩ | ⟨hb0, hb2, hb4, ha0, ha2, ha4⟩
  · exact (D.case_mixed hα hp1 (by omega) (fun x h1 h2 => hgα x (Or.inl ⟨h1, by omega⟩))
      hb0 hb2 hb4 ha0 ha2 ha4).elim
  · exact (D.case_mixed hα (c := p + 2) (by omega) (by omega)
      (fun x h1 h2 => hgα x (Or.inl ⟨by omega, by omega⟩)) hb0 hb2 hb4 ha0 ha2 ha4).elim

/-- The combinatorial core of Proposition 8.2. -/
private theorem RepData.rigidity (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hn₀' : n₀ + 7 ≤ N)
    (hgα : ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + 7 → α n ≠ 0 → g n = α n)
    {n : ℕ} (hn1 : 1 ≤ n) (hnN : n ≤ N) (hαn : α n ≠ 0) : g n = α n := by
  by_cases H : ∃ x y : ℕ, n₀ ≤ x ∧ x ≤ n₀ + 7 ∧ n₀ ≤ y ∧ y ≤ n₀ + 7 ∧
      ((x : ℤ) - y) % 2 = 1 ∧ α x ≠ 0 ∧ α y ≠ 0 ∧ β x ≠ 0 ∧ β y ≠ 0
  · obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy, hαx, hαy, hβx, hβy⟩ := H
    have ex : α x = β x := by
      rw [← hgα x hx1 hx2 hαx, D.hgβ x (by omega) (by omega) hβx]
    have ey : α y = β y := by
      rw [← hgα y hy1 hy2 hαy, D.hgβ y (by omega) (by omega) hβy]
    have hall := aff_agree hα D.hβ ex ey hxy n
    rw [D.hgβ n hn1 hnN (hall ▸ hαn), hall]
  push Not at H
  have bad : ∀ x : ℕ, n₀ ≤ x → x ≤ n₀ + 7 → (α x = 0 ∨ β x = 0) ∨ ∀ y : ℕ, n₀ ≤ y →
      y ≤ n₀ + 7 → ((x : ℤ) - y) % 2 = 1 → α y = 0 ∨ β y = 0 := by
    intro x h1 h2
    by_cases hx : α x = 0 ∨ β x = 0
    · exact Or.inl hx
    · refine Or.inr fun y h3 h4 h5 => ?_
      simp only [not_or] at hx
      by_contra hy
      simp only [not_or] at hy
      exact hy.2 (H x y h1 h2 h3 h4 h5 hx.1 hy.1 hx.2)
  have hg' : ∀ p r, n₀ ≤ p → r ≤ n₀ + 1 → n₀ ≤ r → p ≤ n₀ + 1 →
      ∀ x, (p ≤ x ∧ x ≤ p + 6 ∨ r ≤ x ∧ x ≤ r + 6) → α x ≠ 0 → g x = α x :=
    fun p r h1 h2 h3 h4 x hx => hgα x (by omega) (by omega)
  by_cases hP0 : (α n₀ = 0 ∨ β n₀ = 0) ∧ (α (n₀ + 2) = 0 ∨ β (n₀ + 2) = 0) ∧
      (α (n₀ + 4) = 0 ∨ β (n₀ + 4) = 0) ∧ (α (n₀ + 6) = 0 ∨ β (n₀ + 6) = 0)
  · exact D.covered hα (r := n₀ + 1) (by push_cast; omega) hn₀ (by omega) (by omega) (by omega)
      (hg' _ _ le_rfl le_rfl (by omega) (by omega)) hn1 hnN hαn hP0.1 hP0.2.1 hP0.2.2.1
      hP0.2.2.2
  · -- some point of the class of `n₀` is good, so the class of `n₀ + 1` is covered
    have hx : ∃ x : ℕ, n₀ ≤ x ∧ x ≤ n₀ + 7 ∧ ((x : ℤ) - n₀) % 2 = 0 ∧ ¬ (α x = 0 ∨ β x = 0) := by
      simp only [not_and_or] at hP0
      rcases hP0 with h | h | h | h
      · exact ⟨n₀, le_rfl, by omega, by simp, h⟩
      · exact ⟨n₀ + 2, by omega, by omega, by push_cast; omega, h⟩
      · exact ⟨n₀ + 4, by omega, by omega, by push_cast; omega, h⟩
      · exact ⟨n₀ + 6, by omega, by omega, by push_cast; omega, h⟩
    obtain ⟨x, h1, h2, h3, h4⟩ := hx
    have hc := (bad x h1 h2).resolve_left h4
    exact D.covered hα (p := n₀ + 1) (r := n₀) (by push_cast; omega) (by omega) (by omega)
      hn₀ (by omega) (hg' _ _ (by omega) (by omega) le_rfl le_rfl) hn1 hnN hαn
      (hc _ (by omega) (by omega) (by push_cast; omega))
      (hc _ (by omega) (by omega) (by push_cast; omega))
      (hc _ (by omega) (by omega) (by push_cast; omega))
      (hc _ (by omega) (by omega) (by push_cast; omega))

end Rigidity

/-- **Rigidity outside a bad coset** (Proposition 8.2), for `q = 2^s₀` with `s₀ ≥ 4`: if
`g ∈ S[N]` agrees with the affine function `n ↦ A n + C` wherever the latter is non-zero on a
window `{n₀, …, n₀ + 7} ⊆ {1, …, N}`, then it does so on all of `{1, …, N}`. -/
theorem InS.rigidity (hs : 4 ≤ s₀) {g : ℕ → ZMod (2 ^ s₀)} (hg : InS s₀ N g) {n₀ : ℕ}
    (hn₀ : 1 ≤ n₀) (hn₀' : n₀ + 7 ≤ N) (A C : ZMod (2 ^ s₀))
    (h : ∀ n : ℕ, n₀ ≤ n → n ≤ n₀ + 7 → A * n + C ≠ 0 → g n = A * n + C) :
    ∀ n : ℕ, 1 ≤ n → n ≤ N → A * n + C ≠ 0 → g n = A * n + C := by
  obtain ⟨a, b, -, D⟩ := hg.repData (by omega)
  intro n hn1 hnN hαn
  exact D.rigidity (α := fun n : ℕ => A * (n : ZMod (2 ^ s₀)) + C) (A := A)
    (fun x y => by push_cast; ring)
    hn₀ hn₀' h hn1 hnN hαn


/-! #### Odd step determines the representation (Proposition 8.3) -/

section Rep

variable {s N : ℕ} {g α β : ℕ → ZMod (2 ^ s)} {A a : ZMod (2 ^ s)}

/-- A parity class `{p, …, p + 6}` of `{1, …, 8}` cannot lie in the union of the zero sets of
`β` and of an affine function `α` injective on `{1, …, 8}` with `g = α` off the zeros of `α`. -/
private theorem RepData.not_covered_of_injective (D : RepData s N g β a) (hN : 8 ≤ N)
    (hinj : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 8 → α x ≠ α y)
    (hgα : ∀ n : ℕ, 1 ≤ n → n ≤ N → α n ≠ 0 → g n = α n) {p r : ℕ}
    (hrp : ((r : ℤ) - p) % 2 = 1) (hp1 : 1 ≤ p) (hp8 : p + 6 ≤ 8) (hr1 : 1 ≤ r)
    (hr8 : r + 4 ≤ 8)
    (h0 : α p = 0 ∨ β p = 0) (h1 : α (p + 2) = 0 ∨ β (p + 2) = 0)
    (h2 : α (p + 4) = 0 ∨ β (p + 4) = 0) (h3 : α (p + 6) = 0 ∨ β (p + 6) = 0) : False := by
  have z2 : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 8 → α x = 0 → α y ≠ 0 :=
    fun x y h1 h2 h3 hx hy => hinj x y h1 h2 h3 (hx.trans hy.symm)
  -- two zeros of `β` at distance two in the class of `p`
  have hcons : ∃ x : ℕ, ((x : ℤ) - p) % 2 = 0 ∧ β x = 0 ∧ β (x + 2) = 0 := by
    rcases h0 with ha0 | hb0
    · exact ⟨p + 2, by push_cast; omega,
        h1.resolve_left (z2 p _ hp1 (by omega) (by omega) ha0),
        h2.resolve_left (z2 p _ hp1 (by omega) (by omega) ha0)⟩
    · rcases h1 with ha2 | hb2
      · exact ⟨p + 4, by push_cast; omega,
          h2.resolve_left (z2 (p + 2) _ (by omega) (by omega) (by omega) ha2),
          h3.resolve_left (z2 (p + 2) _ (by omega) (by omega) (by omega) ha2)⟩
      · exact ⟨p, by simp, hb0, hb2⟩
  obtain ⟨x, hxp, hx0, hx2⟩ := hcons
  have r2 := aff_sub D.hβ (x + 2) x 2 (by push_cast; ring)
  push_cast at r2
  rw [hx0, hx2, zero_add] at r2
  have h2a : 2 * a = 0 := by linear_combination -r2
  have hβp : β p = 0 := by rw [aff_even D.hβ h2a (x := p) (y := x) (by omega), hx0]
  have ha := D.a_ne_zero hβp
  have hgr : ∀ y : ℕ, r ≤ y → y ≤ r + 4 → ((y : ℤ) - r) % 2 = 0 → g y = a := by
    intro y h1 h2 h3
    have : β y = a := by rw [aff_odd D.hβ h2a (x := y) (y := p) (by omega), hβp, zero_add]
    rw [D.hgβ y (by omega) (by omega) (this ▸ ha), this]
  have two : ∀ x y : ℕ, r ≤ x → x < y → y ≤ r + 4 → ((x : ℤ) - r) % 2 = 0 →
      ((y : ℤ) - r) % 2 = 0 → α x ≠ 0 → α y ≠ 0 → False := by
    intro x y h1 h2 h3 h4 h5 hx hy
    apply hinj x y (by omega) h2 (by omega)
    rw [← hgα x (by omega) (by omega) hx, ← hgα y (by omega) (by omega) hy,
      hgr x h1 (by omega) h4, hgr y (by omega) h3 h5]
  by_cases har : α r = 0
  · exact two (r + 2) (r + 4) (by omega) (by omega) le_rfl (by push_cast; omega)
      (by push_cast; omega) (z2 r _ hr1 (by omega) (by omega) har)
      (z2 r _ hr1 (by omega) (by omega) har)
  by_cases har2 : α (r + 2) = 0
  · exact two r (r + 4) le_rfl (by omega) le_rfl (by simp) (by push_cast; omega) har
      (z2 (r + 2) _ (by omega) (by omega) (by omega) har2)
  · exact two r (r + 2) le_rfl (by omega) (by omega) (by simp) (by push_cast; omega) har har2

/-- The combinatorial core of Proposition 8.3: an affine function `α`, injective on
`{1, …, 8}`, with `g = α` off the zeros of `α`, equals the associated affine function `β`. -/
private theorem RepData.eq_of_injective (D : RepData s N g β a)
    (hα : ∀ x y : ℕ, α x = α y + (((x : ℤ) - y : ℤ) : ZMod (2 ^ s)) * A) (hN : 8 ≤ N)
    (hinj : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 8 → α x ≠ α y)
    (hgα : ∀ n : ℕ, 1 ≤ n → n ≤ N → α n ≠ 0 → g n = α n) (z : ℕ) : α z = β z := by
  by_cases H : ∃ x y : ℕ, 1 ≤ x ∧ x ≤ 8 ∧ 1 ≤ y ∧ y ≤ 8 ∧
      ((x : ℤ) - y) % 2 = 1 ∧ α x ≠ 0 ∧ α y ≠ 0 ∧ β x ≠ 0 ∧ β y ≠ 0
  · obtain ⟨x, y, hx1, hx2, hy1, hy2, hxy, hαx, hαy, hβx, hβy⟩ := H
    have ex : α x = β x := by
      rw [← hgα x hx1 (by omega) hαx, D.hgβ x hx1 (by omega) hβx]
    have ey : α y = β y := by
      rw [← hgα y hy1 (by omega) hαy, D.hgβ y hy1 (by omega) hβy]
    exact aff_agree hα D.hβ ex ey hxy z
  push Not at H
  exfalso
  by_cases hP : (α 1 = 0 ∨ β 1 = 0) ∧ (α 3 = 0 ∨ β 3 = 0) ∧ (α 5 = 0 ∨ β 5 = 0) ∧
      (α 7 = 0 ∨ β 7 = 0)
  · exact D.not_covered_of_injective hN hinj hgα (p := 1) (r := 2) (by norm_num) le_rfl
      (by norm_num) (by norm_num) (by norm_num) hP.1 hP.2.1 hP.2.2.1 hP.2.2.2
  · have hx : ∃ x : ℕ, 1 ≤ x ∧ x ≤ 7 ∧ ((x : ℤ) - 1) % 2 = 0 ∧ α x ≠ 0 ∧ β x ≠ 0 := by
      simp only [not_and_or, not_or] at hP
      rcases hP with h | h | h | h
      · exact ⟨1, le_rfl, by norm_num, by norm_num, h⟩
      · exact ⟨3, by norm_num, by norm_num, by norm_num, h⟩
      · exact ⟨5, by norm_num, by norm_num, by norm_num, h⟩
      · exact ⟨7, by norm_num, le_rfl, by norm_num, h⟩
    obtain ⟨x, h1, h2, h3, hαx, hβx⟩ := hx
    have hc : ∀ y : ℕ, 1 ≤ y → y ≤ 8 → ((y : ℤ) - 1) % 2 = 1 → α y = 0 ∨ β y = 0 := by
      intro y hy1 hy2 hy3
      by_contra hy
      simp only [not_or] at hy
      exact hy.2 (H x y h1 (by omega) hy1 hy2 (by omega) hαx hy.1 hβx)
    exact D.not_covered_of_injective hN hinj hgα (p := 2) (r := 1) (by norm_num)
      (by norm_num) le_rfl le_rfl (by norm_num) (hc 2 (by norm_num) (by norm_num) (by norm_num))
      (hc 4 (by norm_num) (by norm_num) (by norm_num))
      (hc 6 (by norm_num) (by norm_num) (by norm_num))
      (hc 8 (by norm_num) le_rfl (by norm_num))

end Rep

/-- **Odd step determines the representation** (a variant of Proposition 8.3, with
Lemma 8.1(iv)): for `s₀ ≥ 4` and `N ≥ q`, if `g ∈ S[N]` agrees with an affine function
`A n + C` of odd slope wherever the latter is non-zero on `{1, …, N}`, then
`g = fq s₀ (a n + b)` on `{1, …, N}` for some integers `a ≡ A` and `b ≡ C` modulo `q`. -/
theorem InS.exists_rep_of_odd (hs : 4 ≤ s₀) (hN : 2 ^ s₀ ≤ N) {g : ℕ → ZMod (2 ^ s₀)}
    (hg : InS s₀ N g) (A C : ZMod (2 ^ s₀)) (hA : Odd A.val)
    (h : ∀ n : ℕ, 1 ≤ n → n ≤ N → A * n + C ≠ 0 → g n = A * n + C) :
    ∃ a b : ℤ, (a : ZMod (2 ^ s₀)) = A ∧ (b : ZMod (2 ^ s₀)) = C ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N → g n = fq s₀ (a * n + b) := by
  obtain ⟨a, b, hrep, D⟩ := hg.repData (by omega)
  have hq : 16 ≤ 2 ^ s₀ :=
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ s₀ := Nat.pow_le_pow_right (by norm_num) hs
  have hAodd : Odd (A.val : ℤ) := by exact_mod_cast hA
  have hinj : ∀ x y : ℕ, 1 ≤ x → x < y → y ≤ 8 →
      A * (x : ZMod (2 ^ s₀)) + C ≠ A * (y : ZMod (2 ^ s₀)) + C := by
    intro x y h1 h2 h3 he
    have hAv : ((A.val : ℤ) : ZMod (2 ^ s₀)) = A := by simp
    have : ((A.val : ℤ) : ZMod (2 ^ s₀)) * (((y : ℤ) - x : ℤ) : ZMod (2 ^ s₀)) = 0 := by
      rw [hAv]; push_cast; linear_combination -he
    have h0 := eq_zero_of_odd_mul_eq_zero hAodd this
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have := Int.le_of_dvd (by omega) h0
    have hq' : (16 : ℤ) ≤ ((2 ^ s₀ : ℕ) : ℤ) := by exact_mod_cast hq
    omega
  have hall := D.eq_of_injective (α := fun n : ℕ => A * (n : ZMod (2 ^ s₀)) + C) (A := A)
    (fun x y => by push_cast; ring) (by omega) hinj h
  have h0 := hall 0
  have h1 := hall 1
  simp only [Nat.cast_zero, mul_zero, zero_add, Nat.cast_one, mul_one] at h0 h1
  exact ⟨a, b, by linear_combination h0 - h1, h0.symm, hrep⟩

end MathlibExt.Combinatorics.PeriodicTiling

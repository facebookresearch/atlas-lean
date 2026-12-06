/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Division by powers of two with nearest-even rounding

The operation and arithmetic laws are adapted from the Lean formalization of the Open Compute
Project's 8-bit Floating Point Specification (OFP8, revision 1.0, §5.2.1) and Microscaling
Formats Specification (MX, version 1.0, §6.3).

The characterization gives the distance to the selected multiple and the parity rule at ties.
-/

set_option autoImplicit false

namespace Nat

@[expose] public section

/-- Divide `a` by `2^k` and round to the nearest natural number, choosing the even one on a tie. -/
def divPow2RoundEven (a k : Nat) : Nat :=
  if k = 0 then a else
  let q := a / 2 ^ k
  let r := a % 2 ^ k
  let h := 2 ^ (k - 1)
  if r > h ∨ (r = h ∧ q % 2 = 1) then q + 1 else q

private theorem two_pow_pred (k : Nat) (hk : 0 < k) : 2 ^ k = 2 * 2 ^ (k - 1) := by
  match k, hk with
  | j + 1, _ => exact Nat.pow_succ'

/-- For positive `k`, add half the divisor minus one and the quotient parity, then divide. -/
theorem divPow2RoundEven_adder (a k : Nat) (hk : 0 < k) :
    (a + (2 ^ (k - 1) - 1) + a / 2 ^ k % 2) / 2 ^ k = divPow2RoundEven a k := by
  unfold divPow2RoundEven
  simp only [show k ≠ 0 by omega, ↓reduceIte]
  have hp := two_pow_pred k hk
  have hpos : 0 < 2 ^ (k - 1) := Nat.two_pow_pos _
  have hd := Nat.div_add_mod a (2 ^ k)
  have hr := Nat.mod_lt a (show 0 < 2 ^ k by omega)
  have hq2 := Nat.mod_lt (a / 2 ^ k) (show 0 < 2 by decide)
  generalize a / 2 ^ k = q at hd hq2 ⊢
  generalize a % 2 ^ k = r at hd hr ⊢
  rw [hp] at hr hd ⊢
  generalize 2 ^ (k - 1) = h at hpos hr hd ⊢
  subst hd
  have e : 2 * h * q + r + (h - 1) + q % 2 = (r + (h - 1) + q % 2) + q * (2 * h) := by
    rw [Nat.mul_comm (2 * h) q]; omega
  rw [e, Nat.add_mul_div_right _ _ (by omega)]
  have one : (r + (h - 1) + q % 2) / (2 * h) = 1 →
      (r + (h - 1) + q % 2) / (2 * h) + q = q + 1 := fun e => by omega
  have zero : (r + (h - 1) + q % 2) / (2 * h) = 0 →
      (r + (h - 1) + q % 2) / (2 * h) + q = q := fun e => by omega
  by_cases h1 : r > h
  · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inl h1))]
    exact one (Nat.div_eq_of_lt_le (by clear one zero; omega) (by clear one zero; omega))
  · by_cases h2 : r = h
    · by_cases h3 : q % 2 = 1
      · rw [ite_eq_left_of_eq_true _ _ (eq_true (Or.inr ⟨h2, h3⟩))]
        exact one (Nat.div_eq_of_lt_le (by clear one zero; omega) (by clear one zero; omega))
      · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hc.elim h1 (fun hh => h3 hh.2)))]
        exact zero (Nat.div_eq_of_lt (by clear one zero; omega))
    · rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hc.elim h1 (fun hh => h2 hh.1)))]
      exact zero (Nat.div_eq_of_lt (by clear one zero; omega))

private theorem lt_of_mul_lt_mul_right' {a b c : Nat} (h : a * c < b * c) : a < b :=
  Nat.lt_of_not_le (fun hle => Nat.not_le_of_lt h (Nat.mul_le_mul_right c hle))

/-- Scaling the numerator and divisor by the same power of two preserves the rounded result. -/
theorem divPow2RoundEven_mul_pow (a k j : Nat) :
    divPow2RoundEven (a * 2 ^ j) (k + j) = divPow2RoundEven a k := by
  unfold divPow2RoundEven
  by_cases hk : k = 0
  · subst hk
    by_cases hj : j = 0
    · subst hj; simp
    · have hh : 0 < 2 ^ (j - 1) := Nat.two_pow_pos _
      simp only [Nat.zero_add, hj, ↓reduceIte, Nat.mul_div_cancel _ (Nat.two_pow_pos _),
        Nat.mul_mod_left]
      have h1 : ¬ (0 > 2 ^ (j - 1)) := by omega
      have h2 : ¬ (0 = 2 ^ (j - 1)) := by omega
      simp [h1, h2]
  · have hkj : k + j ≠ 0 := by omega
    simp only [hk, hkj, ↓reduceIte, Nat.pow_add]
    rw [Nat.mul_div_mul_right _ _ (Nat.two_pow_pos _),
      Nat.mul_mod_mul_right]
    have e : k + j - 1 = (k - 1) + j := by omega
    rw [e, Nat.pow_add]
    have hj : 0 < 2 ^ j := Nat.two_pow_pos _
    by_cases h1 : a % 2 ^ k > 2 ^ (k - 1)
    · have : a % 2 ^ k * 2 ^ j > 2 ^ (k - 1) * 2 ^ j := Nat.mul_lt_mul_of_pos_right h1 hj
      simp [h1, this]
    · have h2 : ¬ (a % 2 ^ k * 2 ^ j > 2 ^ (k - 1) * 2 ^ j) := by
        intro hc; exact h1 (lt_of_mul_lt_mul_right' hc)
      have h3 : (a % 2 ^ k * 2 ^ j = 2 ^ (k - 1) * 2 ^ j) ↔ (a % 2 ^ k = 2 ^ (k - 1)) :=
        ⟨fun h => Nat.eq_of_mul_eq_mul_right hj h, fun h => by rw [h]⟩
      simp [h1, h2, h3]

/-- A zero numerator rounds to zero. -/
theorem divPow2RoundEven_zero (k : Nat) : divPow2RoundEven 0 k = 0 := by
  unfold divPow2RoundEven; split <;> simp

/-- The rounded quotient is at most one greater than the Euclidean quotient. -/
theorem divPow2RoundEven_le_div_add_one (a k : Nat) : divPow2RoundEven a k ≤ a / 2 ^ k + 1 := by
  unfold divPow2RoundEven; split
  · subst_vars; simp
  · dsimp only; split <;> omega

/-- The Euclidean quotient is at most the rounded quotient. -/
theorem div_le_divPow2RoundEven (a k : Nat) : a / 2 ^ k ≤ divPow2RoundEven a k := by
  unfold divPow2RoundEven; split
  · subst_vars; simp
  · dsimp only; split <;> omega

/-- A numerator strictly below `c * 2^k` rounds to at most `c`. -/
theorem divPow2RoundEven_le_of_lt (a k c : Nat) (h : a < c * 2 ^ k) : divPow2RoundEven a k ≤ c := by
  have h1 := divPow2RoundEven_le_div_add_one a k
  have h2 : a / 2 ^ k < c := (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k)).mpr h
  omega

/-- An exact multiple of the divisor rounds to its exact quotient. -/
theorem divPow2RoundEven_exact (c k : Nat) : divPow2RoundEven (c * 2 ^ k) k = c := by
  have := divPow2RoundEven_mul_pow c 0 k
  rw [Nat.zero_add] at this
  rw [this]; unfold divPow2RoundEven; simp

/-- A numerator at most `c * 2^k` rounds to at most `c`. -/
theorem divPow2RoundEven_le_of_le (a k c : Nat) (h : a ≤ c * 2 ^ k) : divPow2RoundEven a k ≤ c := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact divPow2RoundEven_le_of_lt a k c h
  · rw [h, divPow2RoundEven_exact]; exact Nat.le_refl _

/-- A numerator at least `c * 2^k` rounds to at least `c`. -/
theorem le_divPow2RoundEven_of_le (a k c : Nat) (h : c * 2 ^ k ≤ a) : c ≤ divPow2RoundEven a k := by
  have h1 := div_le_divPow2RoundEven a k
  have h2 : c ≤ a / 2 ^ k := (Nat.le_div_iff_mul_le (Nat.two_pow_pos k)).mpr h
  omega

/-- Adding an even multiple of the divisor adds that even number to the rounded result. -/
theorem divPow2RoundEven_add_even (t a k : Nat) :
    divPow2RoundEven (2 * t * 2 ^ k + a) k = 2 * t + divPow2RoundEven a k := by
  unfold divPow2RoundEven
  by_cases hk : k = 0
  · subst hk; simp
  · simp only [hk, ↓reduceIte]
    have hp := Nat.two_pow_pos k
    have e1 : (2 * t * 2 ^ k + a) / 2 ^ k = 2 * t + a / 2 ^ k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp]; omega
    have e2 : (2 * t * 2 ^ k + a) % 2 ^ k = a % 2 ^ k := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right]
    rw [e1, e2]
    have e3 : (2 * t + a / 2 ^ k) % 2 = a / 2 ^ k % 2 := by omega
    rw [e3]
    split <;> omega

/-- A numerator strictly below half the divisor rounds to zero when `k` is positive. -/
theorem divPow2RoundEven_eq_zero (n k : Nat) (hk : 0 < k) (h : n < 2 ^ (k - 1)) :
    divPow2RoundEven n k = 0 := by
  unfold divPow2RoundEven
  have hp := two_pow_pred k hk
  have h1 : n / 2 ^ k = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : n % 2 ^ k = n := Nat.mod_eq_of_lt (by omega)
  simp only [show k ≠ 0 by omega, ↓reduceIte, h1, h2]
  rw [ite_eq_right_of_eq_false _ _ (eq_false (fun hc => hc.elim (fun h' => by omega)
    (fun h' => by omega)))]

/-- At a positive exponent, the result is the unique quotient whose multiple is within half
the divisor of `a`, with even parity required at equality. -/
theorem divPow2RoundEven_eq_iff_of_pos (a k q : Nat) (hk : 0 < k) :
    divPow2RoundEven a k = q ↔
      ((a : Int) - ↑(q * 2 ^ k : Nat)).natAbs ≤ 2 ^ (k - 1) ∧
      (((a : Int) - ↑(q * 2 ^ k : Nat)).natAbs = 2 ^ (k - 1) → q % 2 = 0) := by
  unfold divPow2RoundEven
  simp only [ite_eq_right (Nat.ne_of_gt hk)]
  have hdiv := Nat.div_add_mod a (2 ^ k)
  rw [Nat.mul_comm (2 ^ k)] at hdiv
  have hrem := Nat.mod_lt a (Nat.two_pow_pos k)
  have hstep := two_pow_pred k hk
  have hhalf := Nat.two_pow_pos (k - 1)
  generalize a / 2 ^ k = n at hdiv ⊢
  generalize a % 2 ^ k = r at hdiv hrem ⊢
  generalize 2 ^ k = d at hdiv hrem hstep ⊢
  generalize 2 ^ (k - 1) = h at hstep hhalf ⊢
  -- Only the two multiples adjacent to the numerator can be within half a divisor.
  have adjacent (hb : ((a : Int) - ↑(q * d : Nat)).natAbs ≤ h) : q = n ∨ q = n + 1 := by
    have hlo : n ≤ q := by
      by_cases hq : q < n
      · have hmul := Nat.mul_le_mul_right d (show q + 1 ≤ n by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
    have hhi : q ≤ n + 1 := by
      by_cases hq : n + 1 < q
      · have hmul := Nat.mul_le_mul_right d (show n + 1 + 1 ≤ q by omega)
        simp only [Nat.add_mul, Nat.one_mul] at hmul
        omega
      · omega
    omega
  by_cases hlow : q = n
  · subst q
    have hdist : ((a : Int) - ↑(n * d : Nat)).natAbs = r := by omega
    rw [hdist]
    split
    next hup =>
      constructor
      · intro heq
        exact False.elim (by omega)
      · rintro ⟨hbound, htie⟩
        rcases hup with hgt | ⟨heq, hodd⟩
        · omega
        · have heven := htie heq
          omega
    next hdown =>
      constructor
      · intro _
        refine ⟨Nat.le_of_not_gt (fun hgt => hdown (Or.inl hgt)), ?_⟩
        intro heq
        have hnotOdd : n % 2 ≠ 1 := fun hodd => hdown (Or.inr ⟨heq, hodd⟩)
        omega
      · intro _
        rfl
  by_cases hhigh : q = n + 1
  · subst q
    have hdist : ((a : Int) - ↑((n + 1) * d : Nat)).natAbs = d - r := by
      simp only [Nat.add_mul, Nat.one_mul]
      omega
    rw [hdist]
    split
    next hup =>
      constructor
      · intro _
        rcases hup with hgt | ⟨heq, hodd⟩
        · exact ⟨by omega, fun htie => False.elim (by omega)⟩
        · exact ⟨by omega, fun _ => by omega⟩
      · intro _
        rfl
    next hdown =>
      constructor
      · intro heq
        exact False.elim (by omega)
      · rintro ⟨hbound, htie⟩
        have hle : r ≤ h := Nat.le_of_not_gt (fun hgt => hdown (Or.inl hgt))
        have heq : r = h := by
          clear hdown htie
          omega
        have hdistEq : d - r = h := by
          clear hdown htie
          omega
        have heven := htie hdistEq
        have hodd : n % 2 = 1 := by omega
        exact (hdown (Or.inr ⟨heq, hodd⟩)).elim
  constructor
  · intro heq
    split at heq
    · exact (hhigh heq.symm).elim
    · exact (hlow heq.symm).elim
  · intro hx
    exact (adjacent hx.1).elim (fun hn => (hlow hn).elim) (fun hn => (hhigh hn).elim)

/-- The doubled distance to the chosen multiple is at most the divisor, with even parity
required at equality. For `k = 0` the bound forces zero distance and equality is impossible. -/
theorem divPow2RoundEven_eq_iff (a k q : Nat) :
    divPow2RoundEven a k = q ↔
      2 * ((a : Int) - ↑(q * 2 ^ k : Nat)).natAbs ≤ 2 ^ k ∧
      (2 * ((a : Int) - ↑(q * 2 ^ k : Nat)).natAbs = 2 ^ k → q % 2 = 0) := by
  by_cases hk : k = 0
  · subst k
    simp only [divPow2RoundEven, ↓reduceIte, Nat.pow_zero, Nat.mul_one]
    constructor
    · rintro rfl
      simp
    · intro h
      have hbound := h.1
      omega
  · have hpos := Nat.pos_of_ne_zero hk
    rw [divPow2RoundEven_eq_iff_of_pos a k q hpos]
    have hstep := two_pow_pred k hpos
    constructor
    · exact fun ⟨hbound, htie⟩ => ⟨by omega, fun heq => htie (by omega)⟩
    · exact fun ⟨hbound, htie⟩ => ⟨by omega, fun heq => htie (by omega)⟩

end

end Nat

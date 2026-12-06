/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Octet strings

Octet strings are `List UInt8`; lengths are `Nat`. `be n w` is the `w`-octet big-endian
encoding of `n mod 256^w` (RFC 8017 §4.1 I2OSP when `n < 256^w`); `ofBe` reads one back
(RFC 8017 §4.2 OS2IP).
-/

namespace Hkdf

/-- An octet string. -/
abbrev Bytes := List UInt8

/-- The UTF-8 octets of a string; every label in this package is ASCII. -/
def utf8 (s : String) : Bytes := s.toUTF8.toList

/-- `n` zero octets. -/
def zeros (n : Nat) : Bytes := List.replicate n 0

/-- Octet-wise XOR, truncated to the shorter operand. -/
def xorBytes (a b : Bytes) : Bytes := List.zipWith (· ^^^ ·) a b

/-- Big-endian encoding of `n mod 256^w` in exactly `w` octets: the high octets, then
the low one. -/
def be (n : Nat) : Nat → Bytes
  | 0 => []
  | w + 1 => be (n / 256) w ++ [UInt8.ofNat n]

/-- RFC 8017 §4.1 I2OSP: `none` when `n` does not fit in `w` octets. -/
def i2osp (n w : Nat) : Option Bytes :=
  if n < 256 ^ w then some (be n w) else none

/-- Decidable equality of results, for `decide` on concrete counterexamples; scoped to `Hkdf`. -/
scoped instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .ok a, .ok b => if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .error a, .error b =>
    if h : a = b then isTrue (by rw [h]) else isFalse (by intro e; cases e; exact h rfl)
  | .ok _, .error _ => isFalse (by intro e; cases e)
  | .error _, .ok _ => isFalse (by intro e; cases e)

/-- Ceiling division, `N = ceil(L / HashLen)` in RFC 5869 §2.3. -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

@[simp] theorem length_zeros (n : Nat) : (zeros n).length = n := by
  simp [zeros]

@[simp] theorem length_be (n w : Nat) : (be n w).length = w := by
  induction w generalizing n with
  | zero => rfl
  | succ w ih => simp [be, ih]

theorem zeros_append_zeros (a b : Nat) : zeros a ++ zeros b = zeros (a + b) := by
  simp [zeros, List.replicate_append_replicate]

theorem length_xorBytes (a b : Bytes) : (xorBytes a b).length = min a.length b.length := by
  simp [xorBytes]

theorem xorBytes_zeros_right (a : Bytes) : xorBytes a (zeros a.length) = a := by
  induction a with
  | nil => rfl
  | cons x xs ih =>
    simp only [xorBytes, zeros, List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      UInt8.xor_zero, List.cons.injEq, true_and]
    exact ih

theorem be_zero (k : Nat) : be 0 k = zeros k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [be, ih, zeros, List.replicate_succ']

/-- High octets of a number below `256^w` are zero. -/
theorem be_add_of_lt {n w : Nat} (k : Nat) (h : n < 256 ^ w) :
    be n (k + w) = zeros k ++ be n w := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst this
    simp [be_zero, be]
  | succ w ih =>
    have h' : n / 256 < 256 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.pow_succ] at h; exact h)
    show be n ((k + w) + 1) = zeros k ++ be n (w + 1)
    simp only [be, ih h', List.append_assoc]

/-- `be` is injective below `256^w`. -/
theorem be_inj {a b w : Nat} (ha : a < 256 ^ w) (hb : b < 256 ^ w) (h : be a w = be b w) :
    a = b := by
  induction w generalizing a b with
  | zero => simp at ha hb; omega
  | succ w ih =>
    simp only [be] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h (by simp)
    have hdiv : ∀ x, x < 256 ^ (w + 1) → x / 256 < 256 ^ w := fun x hx =>
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.pow_succ] at hx; exact hx)
    have hd : a / 256 = b / 256 := ih (hdiv a ha) (hdiv b hb) h1
    have hm : a % 256 = b % 256 := by
      have := congrArg UInt8.toNat (List.cons.inj h2).1
      simpa [UInt8.toNat_ofNat] using this
    have e1 := Nat.div_add_mod a 256
    have e2 := Nat.div_add_mod b 256
    omega

/-- The number an octet string encodes big-endian; on `w` octets, the inverse of `be · w`
(`ofBe_be_of_lt`). -/
def ofBe (bs : Bytes) : Nat := bs.foldl (fun n b => n * 256 + b.toNat) 0

theorem ofBe_append_singleton (bs : Bytes) (b : UInt8) :
    ofBe (bs ++ [b]) = ofBe bs * 256 + b.toNat := by
  simp [ofBe, List.foldl_append]

/-- Below `256^w`, `be · w` loses nothing. -/
theorem ofBe_be_of_lt {n w : Nat} (h : n < 256 ^ w) : ofBe (be n w) = n := by
  induction w generalizing n with
  | zero =>
    have : n = 0 := by simp at h; omega
    subst this
    rfl
  | succ w ih =>
    have h' : n / 256 < 256 ^ w :=
      (Nat.div_lt_iff_lt_mul (by decide)).2 (by rw [Nat.pow_succ] at h; exact h)
    rw [be, ofBe_append_singleton, ih h', UInt8.toNat_ofNat']
    have := Nat.div_add_mod n 256
    omega

private theorem foldl_ofBe_lt (acc : Nat) (bs : Bytes) :
    bs.foldl (fun n b => n * 256 + b.toNat) acc < (acc + 1) * 256 ^ bs.length := by
  induction bs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    have hb := UInt8.toNat_lt b
    have h1 := ih (acc * 256 + b.toNat)
    have h2 : (acc * 256 + b.toNat + 1) * 256 ^ bs.length ≤ (acc + 1) * 256 * 256 ^ bs.length :=
      Nat.mul_le_mul_right _ (by omega)
    simp only [List.foldl_cons, List.length_cons, Nat.pow_succ']
    rw [← Nat.mul_assoc]
    omega

/-- An octet string of length `w` encodes a number below `256^w`. -/
theorem ofBe_lt (bs : Bytes) : ofBe bs < 256 ^ bs.length := by
  simpa [ofBe] using foldl_ofBe_lt 0 bs

/-- XOR with a fixed octet string of sufficient length is injective. -/
theorem xorBytes_inj_right {k a b : Bytes} (ha : a.length ≤ k.length) (hb : b.length ≤ k.length)
    (hl : a.length = b.length) (h : xorBytes k a = xorBytes k b) : a = b := by
  induction k generalizing a b with
  | nil =>
    simp at ha hb
    simp [ha, hb]
  | cons x xs ih =>
    cases a with
    | nil => cases b with
      | nil => rfl
      | cons _ _ => exact Nat.noConfusion hl
    | cons y ys => cases b with
      | nil => exact Nat.noConfusion hl
      | cons z zs =>
        simp only [xorBytes, List.zipWith_cons_cons, List.cons.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have hyz : y = z := by
          have := congrArg (x ^^^ ·) h1
          simpa [← UInt8.xor_assoc, UInt8.xor_self, UInt8.zero_xor] using this
        simp only [List.length_cons, Nat.add_le_add_iff_right, Nat.add_right_cancel_iff] at ha hb hl
        rw [hyz, ih ha hb hl h2]

/-! ## Ceiling division facts used by every Expand loop -/

theorem le_ceilDiv_mul {a b : Nat} (hb : 0 < b) : a ≤ ceilDiv a b * b := by
  unfold ceilDiv
  have h1 := Nat.div_add_mod (a + b - 1) b
  have h2 := Nat.mod_lt (a + b - 1) hb
  rw [Nat.mul_comm] at h1
  omega

theorem mul_lt_of_lt_ceilDiv {a b j : Nat} (hb : 0 < b) (hj : j < ceilDiv a b) : j * b < a := by
  unfold ceilDiv at hj
  have h1 : (j + 1) * b ≤ (a + b - 1) / b * b := Nat.mul_le_mul_right b hj
  have h2 := Nat.div_mul_le_self (a + b - 1) b
  rw [Nat.succ_mul] at h1
  omega

theorem ceilDiv_le_self {a b : Nat} (hb : 0 < b) : ceilDiv a b ≤ a := by
  unfold ceilDiv
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp [Nat.div_eq_of_lt (show b - 1 < b by omega)]
  · apply Nat.div_le_of_le_mul
    obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    obtain ⟨a', rfl⟩ : ∃ a', a = a' + 1 := ⟨a - 1, by omega⟩
    rw [Nat.succ_mul, Nat.mul_succ]
    omega

theorem ceilDiv_le_of_le_mul {a b n : Nat} (hb : 0 < b) (h : a ≤ n * b) : ceilDiv a b ≤ n := by
  unfold ceilDiv
  have : (a + b - 1) / b < n + 1 := (Nat.div_lt_iff_lt_mul hb).2 (by rw [Nat.succ_mul]; omega)
  omega

theorem ceilDiv_zero (b : Nat) : ceilDiv 0 b = 0 := by
  unfold ceilDiv
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · rfl
  · exact Nat.div_eq_of_lt (by omega)

theorem ceilDiv_pos {a b : Nat} (hb : 0 < b) (ha : 0 < a) : 0 < ceilDiv a b := by
  have := le_ceilDiv_mul (a := a) hb
  rcases Nat.eq_zero_or_pos (ceilDiv a b) with h | h
  · rw [h] at this; omega
  · exact h

end Hkdf

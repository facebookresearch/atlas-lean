/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-!
# Required Insert Count and Base (RFC 9204 §4.5.1)

The §4.5.1.1 encoder transform and decoder pseudo-code, the §4.5.1.2 Base rule, and the
correctness of the reconstruction within its window.
-/

set_option autoImplicit false

namespace ProxygenH3

namespace Spec

/-- §4.5.1.1: `EncInsertCount`; `maxEntries` is `floor(MaxTableCapacity / 32)`. -/
def encodeRic (maxEntries ric : Nat) : Nat :=
  if ric = 0 then 0 else ric % (2 * maxEntries) + 1

/-- §4.5.1.1: the decoder's reconstruction, line by line; `none` is the pseudo-code's `Error`. -/
def decodeRic (maxEntries totalInserts enc : Nat) : Option Nat :=
  let fullRange := 2 * maxEntries
  if enc = 0 then some 0
  else if enc > fullRange then none
  else
    let maxValue := totalInserts + maxEntries
    let maxWrapped := maxValue / fullRange * fullRange
    let ric := maxWrapped + enc - 1
    (if ric > maxValue then (if ric ≤ fullRange then none else some (ric - fullRange))
     else some ric).bind fun r => if r = 0 then none else some r

/-- §4.5.1.2: `Base` from Required Insert Count, Sign and Delta Base; `none` when Sign is 1 and
Required Insert Count is at most Delta Base. -/
def decodeBase (ric : Nat) (sign : Bool) (delta : Nat) : Option Nat :=
  if sign then (if ric ≤ delta then none else some (ric - delta - 1)) else some (ric + delta)

end Spec

theorem wrap_facts (V F : Nat) (hF : 0 < F) :
    V / F * F ≤ V ∧ V < V / F * F + F ∧ (V / F * F = 0 ∨ F ≤ V / F * F) := by
  refine ⟨Nat.div_mul_le_self V F, ?_, ?_⟩
  · have := Nat.lt_div_mul_add (a := V) hF; omega
  · rcases Nat.eq_zero_or_pos (V / F) with h | h
    · left; rw [h, Nat.zero_mul]
    · right; exact Nat.le_mul_of_pos_left F h

/-- §4.5.1.1 is correct: a decoder that has received `T` inserts recovers every Required Insert
Count in the window `T - MaxEntries < ric ≤ T + MaxEntries` from its encoding. -/
theorem spec_decode_encode (M T ric : Nat) (hM : 0 < M) (h0 : 0 < ric) (hle : ric ≤ T + M)
    (hgt : T < ric + M) : Spec.decodeRic M T (Spec.encodeRic M ric) = some ric := by
  have hF : 0 < 2 * M := by omega
  obtain ⟨hW1, hW2, -⟩ := wrap_facts (T + M) (2 * M) hF
  have hs := Nat.mod_lt ric hF
  have hq := Nat.div_add_mod' ric (2 * M)
  -- the window pins the quotient of `ric` to `k` or `k - 1`, where `k * F` is `MaxWrapped`
  have hk1 : ric / (2 * M) ≤ (T + M) / (2 * M) := Nat.div_le_div_right hle
  have hk2 : (T + M) / (2 * M) ≤ ric / (2 * M) + 1 := by
    have : (T + M) / (2 * M) < ric / (2 * M) + 2 := by
      rw [Nat.div_lt_iff_lt_mul hF, Nat.add_mul]; omega
    omega
  simp only [Spec.encodeRic, Spec.decodeRic, Nat.ne_of_gt h0, ite_false]
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  rcases (by omega : (T + M) / (2 * M) = ric / (2 * M) ∨ (T + M) / (2 * M) = ric / (2 * M) + 1) with
    hk | hk
  · rw [hk]
    have hr : ric / (2 * M) * (2 * M) + (ric % (2 * M) + 1) - 1 = ric := by omega
    rw [hr, ite_eq_right (by omega)]
    simp only [Option.bind_some]; rw [ite_eq_right (by omega)]
  · rw [hk, Nat.add_mul, Nat.one_mul]
    have hr : ric / (2 * M) * (2 * M) + 2 * M + (ric % (2 * M) + 1) - 1 = ric + 2 * M := by omega
    rw [hr, ite_eq_left (by omega), ite_eq_right (by omega)]
    simp only [Option.bind_some, Nat.add_sub_cancel]; rw [ite_eq_right (by omega)]

end ProxygenH3

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/- Adapted code in this file is derived from the following source code:

- `proxygen/lib/http/Window.cpp` from Proxygen (https://github.com/meta/proxygen), commit `d195bf2e25f7149e9b63a549a395013b1abe180c`, distributed under the BSD License by Facebook, Inc. and affiliates.

This notice records the external source code adapted in this file. -/

import FormalizedPapers.ComputerScience.IETF.RFC9113Http2Hpack.Frame

/-!
# Flow-control windows (RFC 9113 §6.9.1, §6.9.2, §6.5.2)

`Spec` keeps a window as an unbounded integer that must never exceed `2^31 - 1`. `Model`
transcribes Proxygen's `Window` with its `int32_t` fields. In `outstanding_ + amount` the
`int32_t` operand is converted to `uint32_t`, so C++ computes modulo `2^32` before narrowing to
`int32_t`; Lean's wrapping `Int32` arithmetic on `amount.toInt32` computes the same value. The
narrowing happens before any comparison: `reserve` and `free` store the sum in a local
`const int32_t newOutstanding` (Window.cpp:50, 72) and compare that, so every comparison is
between `int32_t` values, signed, as in `Model`.
-/

set_option autoImplicit false

namespace ProxygenH2

namespace Spec

/-- §6.9.1: a WINDOW_UPDATE of `delta`; exceeding `2^31 - 1` is a FLOW_CONTROL_ERROR. The
§6.9 PROTOCOL_ERROR for a zero increment is raised earlier, by `parseWindowUpdate`
(HTTP2Codec.cpp:928-963), and is not modeled here. -/
def windowUpdate (size : Int) (delta : Nat) : Option Int :=
  if size + delta ≤ 2 ^ 31 - 1 then some (size + delta) else none

/-- §6.9.2: SETTINGS_INITIAL_WINDOW_SIZE changing from `old` to `new` adds `new - old`;
exceeding `2^31 - 1` is a FLOW_CONTROL_ERROR, and the result may be negative. -/
def initialWindowChange (size : Int) (old new : Nat) : Option Int :=
  if size + new - old ≤ 2 ^ 31 - 1 then some (size + new - old) else none

/-- §6.5.2: SETTINGS_INITIAL_WINDOW_SIZE values above `2^31 - 1` are errors; zero is valid. -/
def initialWindowValid (v : Nat) : Bool := v ≤ 2 ^ 31 - 1

end Spec

namespace Model

/-- `proxygen::Window` (Window.h:79-80). -/
structure Window where
  /-- `outstanding_`: octets reserved and not yet freed. -/
  outstanding : Int32
  /-- `capacity_`: the window's capacity. -/
  capacity : Int32
  deriving DecidableEq, Repr

/-- `std::numeric_limits<int32_t>::max()`. -/
def int32Max : Int32 := 2147483647
/-- `std::numeric_limits<int32_t>::min()`. -/
def int32Min : Int32 := -2147483648

/-- `getSize()` (Window.cpp:20-22). -/
def Window.size (w : Window) : Int32 := w.capacity - w.outstanding

/-- `reserve(amount, strict)` (Window.cpp:38-58). The sum is narrowed first,
`const int32_t newOutstanding = outstanding_ + amount;` (line 50), so the strict check
`newOutstanding > capacity_` (line 51) compares two `int32_t` values: a signed comparison. -/
def Window.reserve (w : Window) (amount : UInt32) (strict : Bool) : Window × Bool :=
  if amount > 2147483647 then (w, false)
  else if w.outstanding > 0 ∧ int32Max - amount.toInt32 < w.outstanding then (w, false)
  else if strict ∧ w.outstanding + amount.toInt32 > w.capacity then (w, false)
  else ({ w with outstanding := w.outstanding + amount.toInt32 }, true)

/-- `free(amount)` (Window.cpp:60-79). As in `reserve`, `const int32_t newOutstanding =
outstanding_ - amount;` (line 72) is narrowed before the signed check against
`capacity_ - std::numeric_limits<int32_t>::max()` (line 73). -/
def Window.free (w : Window) (amount : UInt32) : Window × Bool :=
  if amount > 2147483647 then (w, false)
  else if w.outstanding < 0 ∧ int32Min + amount.toInt32 > w.outstanding then (w, false)
  else if w.outstanding - amount.toInt32 < w.capacity - int32Max then (w, false)
  else ({ w with outstanding := w.outstanding - amount.toInt32 }, true)

/-- `setCapacity(capacity)` (Window.cpp:81-98). -/
def Window.setCapacity (w : Window) (c : UInt32) : Window × Bool :=
  if c > 2147483647 then (w, false)
  else if c.toInt32 - w.capacity > 0 ∧ w.size > 0 ∧ c.toInt32 - w.capacity > int32Max - w.size then
    (w, false)
  else ({ w with capacity := c.toInt32 }, true)

/-- `SettingsId::INITIAL_WINDOW_SIZE` validation in `handleSettings` (HTTP2Codec.cpp:802-811). -/
def checkInitialWindow (v : UInt32) : ErrorCode :=
  if v = 0 ∨ v > 2147483647 then .protocolError else .noError

end Model

/-- The window invariant: `0 ≤ capacity_`, and the size and `outstanding_` both lie in
`[-(2^31 - 1), 2^31 - 1]`, so `getSize()` never overflows. -/
structure WInv (w : Model.Window) : Prop where
  cap_nonneg : 0 ≤ w.capacity.toInt
  size_le : w.capacity.toInt - w.outstanding.toInt ≤ 2 ^ 31 - 1
  out_le : w.outstanding.toInt ≤ 2 ^ 31 - 1

private theorem int32_lo (a : Int32) : -2 ^ 31 ≤ a.toInt := by
  have h := a.toBitVec.isLt
  show -2 ^ 31 ≤ a.toBitVec.toInt
  unfold BitVec.toInt
  split <;> omega

private theorem int32_hi (a : Int32) : a.toInt < 2 ^ 31 := by
  have h := a.toBitVec.isLt
  show a.toBitVec.toInt < 2 ^ 31
  unfold BitVec.toInt
  split <;> omega

private theorem toInt32_toInt (u : UInt32) (h : u.toNat < 2 ^ 31) : u.toInt32.toInt = u.toNat := by
  have : u.toInt32.toInt = u.toBitVec.toInt := rfl
  rw [this, BitVec.toInt_eq_toNat_of_lt (by simp [UInt32.toNat_toBitVec] at *; omega)]
  rfl

private theorem sub32 (a b : Int32) (h1 : -2 ^ 31 ≤ a.toInt - b.toInt) (h2 : a.toInt - b.toInt < 2 ^ 31) :
    (a - b).toInt = a.toInt - b.toInt := by
  rw [Int32.toInt_sub]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem add32 (a b : Int32) (h1 : -2 ^ 31 ≤ a.toInt + b.toInt) (h2 : a.toInt + b.toInt < 2 ^ 31) :
    (a + b).toInt = a.toInt + b.toInt := by
  rw [Int32.toInt_add]; exact Int.bmod_eq_of_le (by omega) (by omega)

private theorem max32 : Model.int32Max.toInt = 2 ^ 31 - 1 := by decide
private theorem min32 : Model.int32Min.toInt = -2 ^ 31 := by decide

/-- `getSize()` is the mathematical difference under the invariant. -/
theorem size_toInt (w : Model.Window) (hw : WInv w) :
    (Model.Window.size w).toInt = w.capacity.toInt - w.outstanding.toInt := by
  have := int32_lo w.capacity; have := int32_lo w.outstanding
  have := int32_hi w.capacity; have := int32_hi w.outstanding
  have := hw.cap_nonneg; have := hw.size_le; have := hw.out_le
  exact sub32 _ _ (by omega) (by omega)

/-- §6.9.1: for an increment that `parseWindowUpdate` has validated (nonzero, 31 bits),
`free` succeeds exactly when the enlarged window stays at most `2^31 - 1`; then it adds
`amount` to the size and keeps the invariant. -/
theorem window_free_spec (w : Model.Window) (hw : WInv w) (amount : UInt32) (ha : amount.toNat ≤ 2 ^ 31 - 1) :
    ((Model.Window.free w amount).2 = true ↔
      (Spec.windowUpdate (Model.Window.size w).toInt amount.toNat).isSome) ∧
    ((Model.Window.free w amount).2 = true →
      (Model.Window.size (Model.Window.free w amount).1).toInt = (Model.Window.size w).toInt + amount.toNat ∧
      WInv (Model.Window.free w amount).1) := by
  have := int32_lo w.capacity; have := int32_lo w.outstanding
  have := int32_hi w.capacity; have := int32_hi w.outstanding
  have := hw.cap_nonneg; have := hw.size_le; have := hw.out_le
  have hs := size_toInt w hw
  have ha' := toInt32_toInt amount (by omega)
  have hng : ¬ amount > 2147483647 := by simp [GT.gt, UInt32.lt_iff_toNat_lt]; omega
  have hz : (0 : Int32).toInt = 0 := by decide
  have hlim := add32 Model.int32Min amount.toInt32 (by rw [min32, ha']; omega) (by rw [min32, ha']; omega)
  rw [min32, ha'] at hlim
  have hcm := sub32 w.capacity Model.int32Max (by rw [max32]; omega) (by rw [max32]; omega)
  rw [max32] at hcm
  have hu : ¬ (w.outstanding < 0 ∧ Model.int32Min + amount.toInt32 > w.outstanding) ↔
      -2 ^ 31 ≤ w.outstanding.toInt - amount.toNat := by
    simp only [GT.gt, Int32.lt_iff_toInt_lt, hz, hlim]
    exact ⟨fun hn => Decidable.byContradiction fun hc => hn ⟨by omega, by omega⟩,
      fun hle ⟨_, _⟩ => by omega⟩
  unfold Model.Window.free Spec.windowUpdate
  rw [ite_eq_right hng, hs]
  by_cases hu' : w.outstanding < 0 ∧ Model.int32Min + amount.toInt32 > w.outstanding
  · have : ¬ (-2 ^ 31 ≤ w.outstanding.toInt - amount.toNat) := fun h => (hu.mpr h) hu'
    rw [ite_eq_left hu', ite_eq_right (by omega)]; simp
  rw [ite_eq_right hu']
  have hsub := sub32 w.outstanding amount.toInt32 (by rw [ha']; exact hu.mp hu') (by rw [ha']; omega)
  rw [ha'] at hsub
  have hl : (w.outstanding - amount.toInt32 < w.capacity - Model.int32Max) ↔
      ¬ (w.capacity.toInt - w.outstanding.toInt + amount.toNat ≤ 2 ^ 31 - 1) := by
    simp only [Int32.lt_iff_toInt_lt, hsub, hcm]
    exact ⟨fun h1 h2 => by omega, fun h1 => by omega⟩
  by_cases hl' : w.outstanding - amount.toInt32 < w.capacity - Model.int32Max
  · rw [ite_eq_left hl', ite_eq_right (hl.mp hl')]; simp
  · have hok := Decidable.not_not.mp (mt hl.mpr hl')
    rw [ite_eq_right hl', ite_eq_left hok]
    have hinv : WInv { w with outstanding := w.outstanding - amount.toInt32 } :=
      ⟨hw.cap_nonneg, by simp only; rw [hsub]; omega, by simp only; rw [hsub]; omega⟩
    refine ⟨by simp, fun _ => ⟨?_, hinv⟩⟩
    rw [size_toInt _ hinv]; simp only; rw [hsub]; omega

/-- §6.9.2: `setCapacity` succeeds exactly when the adjusted window stays at most `2^31 - 1`;
then the size changes by `new - old` and the invariant holds. -/
theorem window_setCapacity_spec (w : Model.Window) (hw : WInv w) (c : UInt32) (hc : c.toNat ≤ 2 ^ 31 - 1) :
    ((Model.Window.setCapacity w c).2 = true ↔
      (Spec.initialWindowChange (Model.Window.size w).toInt w.capacity.toInt.toNat c.toNat).isSome) ∧
    ((Model.Window.setCapacity w c).2 = true →
      (Model.Window.size (Model.Window.setCapacity w c).1).toInt =
        (Model.Window.size w).toInt + c.toNat - w.capacity.toInt ∧
      WInv (Model.Window.setCapacity w c).1) := by
  have := int32_lo w.capacity; have := int32_lo w.outstanding
  have := int32_hi w.capacity; have := int32_hi w.outstanding
  have := hw.cap_nonneg; have := hw.size_le; have := hw.out_le
  have hs := size_toInt w hw
  have hc' := toInt32_toInt c (by omega)
  have hng : ¬ c > 2147483647 := by simp [GT.gt, UInt32.lt_iff_toNat_lt]; omega
  have hcap : (w.capacity.toInt.toNat : Int) = w.capacity.toInt := Int.toNat_of_nonneg hw.cap_nonneg
  have hdiff := sub32 c.toInt32 w.capacity (by rw [hc']; omega) (by rw [hc']; omega)
  rw [hc'] at hdiff
  have hz : (0 : Int32).toInt = 0 := by decide
  -- `INT32_MAX - size` is evaluated only when `size > 0`, where it cannot overflow
  have hms : 0 < (Model.Window.size w).toInt →
      (Model.int32Max - Model.Window.size w).toInt = 2 ^ 31 - 1 - (w.capacity.toInt - w.outstanding.toInt) := by
    intro hp; rw [sub32 _ _ (by rw [max32]; omega) (by rw [max32]; omega), max32, hs]
  have hiff : (c.toInt32 - w.capacity > 0 ∧ Model.Window.size w > 0 ∧
      c.toInt32 - w.capacity > Model.int32Max - Model.Window.size w) ↔
      ¬ (w.capacity.toInt - w.outstanding.toInt + c.toNat - w.capacity.toInt ≤ 2 ^ 31 - 1) := by
    constructor
    · rintro ⟨-, h2, h3⟩
      have h2' := Int32.lt_iff_toInt_lt.mp h2; rw [hz] at h2'
      have h3' := Int32.lt_iff_toInt_lt.mp h3; rw [hdiff, hms h2'] at h3'
      rw [hs] at h2'; omega
    · intro hn
      have h2' : 0 < (Model.Window.size w).toInt := by rw [hs]; omega
      exact ⟨Int32.lt_iff_toInt_lt.mpr (by rw [hz, hdiff]; omega), Int32.lt_iff_toInt_lt.mpr (by rw [hz]; exact h2'),
        Int32.lt_iff_toInt_lt.mpr (by rw [hdiff, hms h2']; omega)⟩
  unfold Model.Window.setCapacity Spec.initialWindowChange
  rw [ite_eq_right hng, hs, hcap]
  by_cases hf : c.toInt32 - w.capacity > 0 ∧ Model.Window.size w > 0 ∧
      c.toInt32 - w.capacity > Model.int32Max - Model.Window.size w
  · rw [ite_eq_left hf, ite_eq_right (hiff.mp hf)]; simp
  · have hok := Decidable.not_not.mp (mt hiff.mpr hf)
    rw [ite_eq_right hf, ite_eq_left hok]
    have hinv : WInv { w with capacity := c.toInt32 } :=
      ⟨by simp only; rw [hc']; omega, by simp only; rw [hc']; omega, hw.out_le⟩
    refine ⟨by simp, fun _ => ⟨?_, hinv⟩⟩
    rw [size_toInt _ hinv]; simp only; rw [hc']; omega

/-- `reserve` keeps the invariant and subtracts `amount` from the size when it succeeds. -/
theorem window_reserve_spec (w : Model.Window) (hw : WInv w) (amount : UInt32) (strict : Bool)
    (h : (Model.Window.reserve w amount strict).2 = true) :
    (Model.Window.size (Model.Window.reserve w amount strict).1).toInt = (Model.Window.size w).toInt - amount.toNat ∧
    WInv (Model.Window.reserve w amount strict).1 := by
  have := int32_lo w.capacity; have := int32_lo w.outstanding
  have := int32_hi w.capacity; have := int32_hi w.outstanding
  have := hw.cap_nonneg; have := hw.size_le; have := hw.out_le
  have hz : (0 : Int32).toInt = 0 := by decide
  unfold Model.Window.reserve at h ⊢
  by_cases hg : amount > 2147483647
  · rw [ite_eq_left hg] at h; cases h
  rw [ite_eq_right hg] at h ⊢
  have ha : amount.toNat ≤ 2 ^ 31 - 1 := by simp [GT.gt, UInt32.lt_iff_toNat_lt] at hg; omega
  have ha' := toInt32_toInt amount (by omega)
  have hlim := sub32 Model.int32Max amount.toInt32 (by rw [max32, ha']; omega) (by rw [max32, ha']; omega)
  rw [max32, ha'] at hlim
  by_cases ho : w.outstanding > 0 ∧ Model.int32Max - amount.toInt32 < w.outstanding
  · rw [ite_eq_left ho] at h; cases h
  rw [ite_eq_right ho] at h ⊢
  have hfit : w.outstanding.toInt + amount.toNat ≤ 2 ^ 31 - 1 := by
    have : ¬ (0 < w.outstanding.toInt ∧ 2 ^ 31 - 1 - (amount.toNat : Int) < w.outstanding.toInt) := by
      simpa only [GT.gt, Int32.lt_iff_toInt_lt, hz, hlim] using ho
    exact Decidable.byContradiction fun hc => this ⟨by omega, by omega⟩
  have hsum := add32 w.outstanding amount.toInt32 (by rw [ha']; omega) (by rw [ha']; omega)
  rw [ha'] at hsum
  by_cases hs : strict ∧ w.outstanding + amount.toInt32 > w.capacity
  · rw [ite_eq_left hs] at h; cases h
  rw [ite_eq_right hs]
  have hinv : WInv { w with outstanding := w.outstanding + amount.toInt32 } :=
    ⟨hw.cap_nonneg, by simp only; rw [hsum]; omega, by simp only; rw [hsum]; omega⟩
  refine ⟨?_, hinv⟩
  rw [size_toInt _ hinv, size_toInt _ hw]; simp only; rw [hsum]; omega

end ProxygenH2

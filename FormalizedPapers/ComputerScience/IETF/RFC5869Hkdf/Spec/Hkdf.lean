/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC5869Hkdf.Spec.Hmac

/-!
# RFC 5869 HKDF

Extract (§2.2) and Expand (§2.3) over an opaque hash. The Expand domain is the RFC's:
`PRK` of at least `HashLen` octets and `L ≤ 255 * HashLen`; a larger `L` is an error.
-/

namespace Hkdf.Spec

/-- §2.2: `PRK = HMAC-Hash(salt, IKM)`; a salt that is not provided is `HashLen` zeros. -/
def extract (h : HashFn) (salt : Option Bytes) (ikm : Bytes) : Bytes :=
  hmac h (salt.getD (zeros h.L)) ikm

/-- §2.3 blocks `T(i), T(i+1), ...`: `blocksFrom h prk info n prev i` lists `n` blocks, where
`prev` is the block before `T(i)` and each counter is the single octet `i`. -/
def blocksFrom (h : HashFn) (prk info : Bytes) : Nat → Bytes → Nat → List Bytes
  | 0, _, _ => []
  | n + 1, prev, i =>
    let t := hmac h prk (prev ++ info ++ [UInt8.ofNat i])
    t :: blocksFrom h prk info n t (i + 1)

/-- `T(1) .. T(n)` with `T(0)` the empty string. -/
def blocks (h : HashFn) (prk info : Bytes) (n : Nat) : List Bytes :=
  blocksFrom h prk info n [] 1

/-- The only Expand error: `L > 255 * HashLen`. -/
inductive ExpandError where
  | outputTooLong
  deriving DecidableEq, Repr

/-- §2.3: `OKM` is the first `L` octets of `T(1) | ... | T(N)`, `N = ceil(L / HashLen)`. -/
def expand (h : HashFn) (prk info : Bytes) (L : Nat) : Except ExpandError Bytes :=
  if 255 * h.L < L then .error .outputTooLong
  else .ok ((blocks h prk info (ceilDiv L h.L)).flatten.take L)

/-- §2.3 input condition on `PRK` ("at least HashLen octets"). `expand` is total, so no theorem
assumes it; it records the RFC's precondition, which `Model.Fizz.expand` enforces as exactly
`HashLen` (`expand_aborts_on_long_prk`). -/
def PrkOk (h : HashFn) (prk : Bytes) : Prop := h.L ≤ prk.length

/-- §2.2 applied then §2.3. -/
def hkdf (h : HashFn) (salt : Option Bytes) (ikm info : Bytes) (L : Nat) : Except ExpandError Bytes :=
  expand h (extract h salt ikm) info L

theorem length_blocksFrom (h : HashFn) (prk info : Bytes) (n : Nat) (prev : Bytes) (i : Nat) :
    (blocksFrom h prk info n prev i).length = n := by
  induction n generalizing prev i with
  | zero => rfl
  | succ n ih => simp [blocksFrom, ih]

theorem length_flatten_blocksFrom {h : HashFn} (hw : h.WF) (prk info : Bytes) (n : Nat)
    (prev : Bytes) (i : Nat) : (blocksFrom h prk info n prev i).flatten.length = n * h.L := by
  induction n generalizing prev i with
  | zero => simp [blocksFrom]
  | succ n ih =>
    simp only [blocksFrom, List.flatten_cons, List.length_append, length_hmac hw, ih, Nat.succ_mul]
    omega

/-- The octets Expand returns on its domain. -/
def expandValue (h : HashFn) (prk info : Bytes) (L : Nat) : Bytes :=
  (blocks h prk info (ceilDiv L h.L)).flatten.take L

theorem expand_eq_value {h : HashFn} {L : Nat} (hL : L ≤ 255 * h.L) (prk info : Bytes) :
    expand h prk info L = .ok (expandValue h prk info L) := by
  simp [expand, expandValue, Nat.not_lt.mpr hL]

theorem length_expandValue {h : HashFn} (hw : h.WF) (prk info : Bytes) (L : Nat) :
    (expandValue h prk info L).length = L := by
  rw [expandValue, List.length_take, blocks, length_flatten_blocksFrom hw]
  have := le_ceilDiv_mul (a := L) hw.pos
  omega

/-- §2.2: the zero-length salt and the absent salt give the same `PRK` (needs `HashLen ≤ B`). -/
theorem extract_nil_eq_none {h : HashFn} (hw : h.WF) (ikm : Bytes) :
    extract h (some []) ikm = extract h none ikm := by
  simp only [extract, Option.getD_some, Option.getD_none]
  exact (hmac_zeros_eq_nil hw.le ikm).symm

theorem length_extract {h : HashFn} (hw : h.WF) (salt : Option Bytes) (ikm : Bytes) :
    (extract h salt ikm).length = h.L := length_hmac hw _ _

/-- With a well-formed hash family (`h.WF`) and `L ≤ 255 * HashLen`, Expand succeeds with
exactly `L` octets. -/
theorem expand_ok {h : HashFn} (hw : h.WF) (prk info : Bytes) {L : Nat} (hL : L ≤ 255 * h.L) :
    ∃ okm, expand h prk info L = .ok okm ∧ okm.length = L := by
  refine ⟨(blocks h prk info (ceilDiv L h.L)).flatten.take L, ?_, ?_⟩
  · simp [expand, Nat.not_lt.mpr hL]
  · rw [List.length_take, blocks, length_flatten_blocksFrom hw]
    have := le_ceilDiv_mul (a := L) hw.pos
    omega

/-- Expand fails exactly when `L > 255 * HashLen`. -/
theorem expand_error_iff (h : HashFn) (prk info : Bytes) (L : Nat) :
    expand h prk info L = .error .outputTooLong ↔ 255 * h.L < L := by
  unfold expand
  split <;> simp_all

/-- Every counter octet Expand uses is in `1 .. 255`: `N ≤ 255` on the RFC domain. -/
theorem ceilDiv_le_255 {h : HashFn} (hw : h.WF) {L : Nat} (hL : L ≤ 255 * h.L) :
    ceilDiv L h.L ≤ 255 :=
  ceilDiv_le_of_le_mul hw.pos hL

theorem take_flatten_blocksFrom_prefix {h : HashFn} (hw : h.WF) (prk info : Bytes) :
    ∀ (m n : Nat) (prev : Bytes) (i : Nat), m ≤ n →
      (blocksFrom h prk info m prev i).flatten =
        (blocksFrom h prk info n prev i).flatten.take (m * h.L)
  | 0, n, prev, i, _ => by simp [blocksFrom]
  | m + 1, n + 1, prev, i, hmn => by
    have ih := take_flatten_blocksFrom_prefix hw prk info m n
      (hmac h prk (prev ++ info ++ [UInt8.ofNat i])) (i + 1) (by omega)
    have ht : (hmac h prk (prev ++ info ++ [UInt8.ofNat i])).length ≤ (m + 1) * h.L := by
      rw [length_hmac hw, Nat.add_mul, Nat.one_mul]; omega
    simp only [blocksFrom, List.flatten_cons]
    rw [ih, List.take_append, List.take_of_length_le ht, length_hmac hw]
    congr 2
    rw [Nat.add_mul, Nat.one_mul]
    omega
  | _ + 1, 0, _, _, hmn => by omega

/-- A shorter output is a prefix of a longer one (same `PRK` and `info`). -/
theorem expand_prefix {h : HashFn} (hw : h.WF) (prk info : Bytes) {L₁ L₂ : Nat} (h12 : L₁ ≤ L₂)
    (h2 : L₂ ≤ 255 * h.L) {o₁ o₂ : Bytes} (e1 : expand h prk info L₁ = .ok o₁)
    (e2 : expand h prk info L₂ = .ok o₂) : o₁ <+: o₂ := by
  have h1 : ¬ 255 * h.L < L₁ := by omega
  have h2' : ¬ 255 * h.L < L₂ := by omega
  simp only [expand, h1, h2', ↓reduceIte, Except.ok.injEq] at e1 e2
  subst e1 e2
  have hm : ceilDiv L₁ h.L ≤ ceilDiv L₂ h.L := Nat.div_le_div_right (by omega)
  have hle : L₁ ≤ ceilDiv L₁ h.L * h.L := le_ceilDiv_mul hw.pos
  rw [blocks, blocks, take_flatten_blocksFrom_prefix hw prk info _ _ [] 1 hm, List.take_take,
    Nat.min_eq_left hle]
  have : (blocksFrom h prk info (ceilDiv L₂ h.L) [] 1).flatten.take L₁ =
      ((blocksFrom h prk info (ceilDiv L₂ h.L) [] 1).flatten.take L₂).take L₁ := by
    rw [List.take_take, Nat.min_eq_left h12]
  rw [this]
  exact List.take_prefix _ _

end Hkdf.Spec

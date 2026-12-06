/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Proxygen.Rfc9651Model
import FormalizedPapers.ComputerScience.IETF.RFC9651StructuredFields.Spec.Lemmas

/-!
# Relation: Proxygen's `isValidUtf8` is RFC 3629 well-formedness

`isValidUtf8_eq`: the decoder's and encoder's code-point validator (lead-byte ranges,
continuation bytes, overlong 3- and 4-byte forms, surrogates, the 0x10FFFF bound) accepts exactly
the octet strings of the RFC 3629 Section 4 ABNF.

The rejection test only depends on the code point divided by 64 for 2- and 3-byte sequences and
by 4096 for 4-byte ones; once the last continuation bytes are factored out, the remaining
decisions range over at most 16 x 256 lead and first-continuation octets and are checked by the
kernel.
-/

namespace StructuredFields.Proxygen.Rfc9651

open StructuredFields.Spec (uint8_forall)

theorem low6_lt : ∀ b : UInt8, (b &&& 0x3f).toNat < 64 := uint8_forall (by decide +kernel)

theorem fold6_eq (cp : Nat) (b : UInt8) : fold6 cp b = cp * 64 + (b &&& 0x3f).toNat := by
  unfold fold6
  rw [← Nat.shiftLeft_add_eq_or_of_lt (low6_lt b) cp, Nat.shiftLeft_eq]

/-! Thresholds that are multiples of 64 cannot separate `x * 64` from `x * 64 + y` (`y < 64`).
Each comparison is rewritten on its own so that `omega` only sees atomic goals (negating a goal
that contains a conjunction makes `omega` use classical lemmas). -/

theorem lt_low (x y T : Nat) (hy : y < 64) (hT : T % 64 = 0) :
    decide (x * 64 + y < T) = decide (x * 64 < T) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega

theorem ge_low (x y T : Nat) (hy : y < 64) (hT : T % 64 = 0) :
    decide (x * 64 + y ≥ T) = decide (x * 64 ≥ T) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega

theorem le_low (x y M : Nat) (hy : y < 64) (hM : (M + 1) % 64 = 0) :
    decide (x * 64 + y ≤ M) = decide (x * 64 ≤ M) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega

theorem gt_low (x y M : Nat) (hy : y < 64) (hM : (M + 1) % 64 = 0) :
    decide (x * 64 + y > M) = decide (x * 64 > M) := by
  apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega

theorem cpRejected_low (n x y : Nat) (hy : y < 64) :
    cpRejected n (x * 64 + y) = cpRejected n (x * 64) := by
  unfold cpRejected
  rw [lt_low x y 0x800 hy (by decide), lt_low x y 0x10000 hy (by decide),
    ge_low x y 0xd800 hy (by decide), le_low x y 0xdfff hy (by decide),
    gt_low x y 0x10ffff hy (by decide)]

/-- For 4-byte sequences the surrogate bounds are not multiples of 4096, but below `x = 16`
the overlong check rejects both sides and from `x = 16` on neither side is a surrogate. -/
theorem cpRejected4_low (x z w : Nat) (hz : z < 64) (hw : w < 64) :
    cpRejected 3 ((x * 64 + z) * 64 + w) = cpRejected 3 (x * 64 * 64) := by
  rw [cpRejected_low 3 (x * 64 + z) w hw]
  rcases Nat.lt_or_ge x 16 with hx | hx
  · have h1 : decide ((x * 64 + z) * 64 < 0x10000) = true := decide_eq_true (by omega)
    have h0 : decide (x * 64 * 64 < 0x10000) = true := decide_eq_true (by omega)
    unfold cpRejected
    rw [h1, h0]
    rfl
  · have a1 : decide ((x * 64 + z) * 64 < 0x10000) = false := decide_eq_false (by omega)
    have a0 : decide (x * 64 * 64 < 0x10000) = false := decide_eq_false (by omega)
    have b1 : decide ((x * 64 + z) * 64 ≥ 0xd800) = true := decide_eq_true (by omega)
    have b0 : decide (x * 64 * 64 ≥ 0xd800) = true := decide_eq_true (by omega)
    have c1 : decide ((x * 64 + z) * 64 ≤ 0xdfff) = false := decide_eq_false (by omega)
    have c0 : decide (x * 64 * 64 ≤ 0xdfff) = false := decide_eq_false (by omega)
    have d : decide ((x * 64 + z) * 64 > 0x10ffff) = decide (x * 64 * 64 > 0x10ffff) := by
      apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; constructor <;> intro h <;> omega
    unfold cpRejected
    rw [a1, a0, b1, b0, c1, c0, d]
    rfl

theorem isCont_eq : ∀ b, isCont b = isUtf8Tail b := uint8_forall (by decide +kernel)

/-- Lead octets 0xc2-0xdf: no 2-byte code point is rejected. -/
theorem lead2 : ∀ c b : UInt8, (0xc2 ≤ c && c ≤ 0xdf) = true →
    cpRejected 1 (fold6 (c &&& 0x1f).toNat b) = false := by
  intro c b hc
  rw [fold6_eq, cpRejected_low _ _ _ (low6_lt b)]
  revert c
  refine uint8_forall ?_
  decide +kernel

/-- Lead octets 0xe0-0xef with first continuation `b1`. -/
theorem lead3 : ∀ k, k < 16 → ∀ m, m < 256 →
    (isCont (UInt8.ofNat m) && !cpRejected 2 ((fold6 ((UInt8.ofNat (0xe0 + k)) &&& 0x0f).toNat
      (UInt8.ofNat m)) * 64)) =
    (if UInt8.ofNat (0xe0 + k) == 0xe0 then inRange 0xa0 0xbf (UInt8.ofNat m)
     else if UInt8.ofNat (0xe0 + k) == 0xed then inRange 0x80 0x9f (UInt8.ofNat m)
     else isUtf8Tail (UInt8.ofNat m)) := by
  decide +kernel

/-- Lead octets 0xf0-0xf4 with first continuation `b1`. -/
theorem lead4 : ∀ k, k < 5 → ∀ m, m < 256 →
    (isCont (UInt8.ofNat m) && !cpRejected 3 ((fold6 ((UInt8.ofNat (0xf0 + k)) &&& 0x07).toNat
      (UInt8.ofNat m)) * 64 * 64)) =
    (if UInt8.ofNat (0xf0 + k) == 0xf0 then inRange 0x90 0xbf (UInt8.ofNat m)
     else if UInt8.ofNat (0xf0 + k) == 0xf4 then inRange 0x80 0x8f (UInt8.ofNat m)
     else isUtf8Tail (UInt8.ofNat m)) := by
  decide +kernel

theorem lead3' (c b1 : UInt8) (hc : (c ≥ 0xe0 && c ≤ 0xef) = true) :
    (isCont b1 && !cpRejected 2 ((fold6 (c &&& 0x0f).toNat b1) * 64)) =
    (if c == 0xe0 then inRange 0xa0 0xbf b1
     else if c == 0xed then inRange 0x80 0x9f b1 else isUtf8Tail b1) := by
  have hk : c.toNat - 0xe0 < 16 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at hc
    simp at hc; omega
  have := lead3 (c.toNat - 0xe0) hk b1.toNat (UInt8.toNat_lt_size b1)
  have hc' : UInt8.ofNat (0xe0 + (c.toNat - 0xe0)) = c := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at hc
    simp at hc
    rw [show 0xe0 + (c.toNat - 0xe0) = c.toNat by omega, UInt8.ofNat_toNat]
  rw [hc', UInt8.ofNat_toNat] at this
  exact this

theorem lead4' (c b1 : UInt8) (hc : (c ≥ 0xf0 && c ≤ 0xf4) = true) :
    (isCont b1 && !cpRejected 3 ((fold6 (c &&& 0x07).toNat b1) * 64 * 64)) =
    (if c == 0xf0 then inRange 0x90 0xbf b1
     else if c == 0xf4 then inRange 0x80 0x8f b1 else isUtf8Tail b1) := by
  have hk : c.toNat - 0xf0 < 5 := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at hc
    simp at hc; omega
  have := lead4 (c.toNat - 0xf0) hk b1.toNat (UInt8.toNat_lt_size b1)
  have hc' : UInt8.ofNat (0xf0 + (c.toNat - 0xf0)) = c := by
    simp only [Bool.and_eq_true, decide_eq_true_eq, ge_iff_le, UInt8.le_iff_toNat_le] at hc
    simp at hc
    rw [show 0xf0 + (c.toNat - 0xf0) = c.toNat by omega, UInt8.ofNat_toNat]
  rw [hc', UInt8.ofNat_toNat] at this
  exact this

/-- The lead-octet dispatch of RFC 3629 for octets 0xe0-0xef, regrouped. -/
theorem spec3_regroup : ∀ c : UInt8, (c ≥ 0xe0 && c ≤ 0xef) = true →
    ((c == 0xe0) = true ∨ (inRange 0xe1 0xec c || inRange 0xee 0xef c) = true ∨ (c == 0xed) = true) ∧
    (inRange 0xe1 0xec c || inRange 0xee 0xef c) = (!(c == 0xe0) && !(c == 0xed)) :=
  uint8_forall (by decide +kernel)

theorem spec4_regroup : ∀ c : UInt8, (c ≥ 0xf0 && c ≤ 0xf4) = true →
    inRange 0xf1 0xf3 c = (!(c == 0xf0) && !(c == 0xf4)) :=
  uint8_forall (by decide +kernel)

theorem lead_ranges : ∀ c : UInt8,
    (inRange 0xc2 0xdf c = (c ≥ 0xc2 && c ≤ 0xdf)) ∧
    ((c == 0xe0 || inRange 0xe1 0xec c || inRange 0xee 0xef c || c == 0xed) = (c ≥ 0xe0 && c ≤ 0xef)) ∧
    ((c == 0xf0 || inRange 0xf1 0xf3 c || c == 0xf4) = (c ≥ 0xf0 && c ≤ 0xf4)) :=
  uint8_forall (by decide +kernel)

theorem rej3_reduce (x : Nat) (b2 : UInt8) :
    cpRejected 2 (fold6 x b2) = cpRejected 2 (x * 64) := by
  rw [fold6_eq, cpRejected_low _ _ _ (low6_lt b2)]

theorem rej4_reduce (y : Nat) (b2 b3 : UInt8) :
    cpRejected 3 (fold6 (fold6 y b2) b3) = cpRejected 3 (y * 64 * 64) := by
  rw [fold6_eq, fold6_eq, cpRejected4_low _ _ _ (low6_lt b2) (low6_lt b3)]

/-- One validation step of each side, with the validity of the three possible suffixes as
parameters `v1` (after one octet), `v2` (after two), `v3` (after three), `v4` (after four). -/
def modelStep (c b1 b2 b3 : UInt8) (v1 v2 v3 v4 : Bool) : Bool :=
  if c ≤ 0x7f then v1
  else if c ≥ 0xc2 && c ≤ 0xdf then isCont b1 && !cpRejected 1 (fold6 (c &&& 0x1f).toNat b1) && v2
  else if c ≥ 0xe0 && c ≤ 0xef then
    isCont b1 && isCont b2 && !cpRejected 2 (fold6 (fold6 (c &&& 0x0f).toNat b1) b2) && v3
  else if c ≥ 0xf0 && c ≤ 0xf4 then
    isCont b1 && isCont b2 && isCont b3 &&
      !cpRejected 3 (fold6 (fold6 (fold6 (c &&& 0x07).toNat b1) b2) b3) && v4
  else false

/-- The RFC 3629 case split on a lead byte `c` and the bytes after it, with `v1` to `v4` the
verdicts on the rest of the input. -/
def specStep (c b1 b2 b3 : UInt8) (v1 v2 v3 v4 : Bool) : Bool :=
  if c ≤ 0x7f then v1
  else if inRange 0xc2 0xdf c then isUtf8Tail b1 && v2
  else if c == 0xe0 then inRange 0xa0 0xbf b1 && isUtf8Tail b2 && v3
  else if inRange 0xe1 0xec c || inRange 0xee 0xef c then isUtf8Tail b1 && isUtf8Tail b2 && v3
  else if c == 0xed then inRange 0x80 0x9f b1 && isUtf8Tail b2 && v3
  else if c == 0xf0 then inRange 0x90 0xbf b1 && isUtf8Tail b2 && isUtf8Tail b3 && v4
  else if inRange 0xf1 0xf3 c then isUtf8Tail b1 && isUtf8Tail b2 && isUtf8Tail b3 && v4
  else if c == 0xf4 then inRange 0x80 0x8f b1 && isUtf8Tail b2 && isUtf8Tail b3 && v4
  else false

theorem modelStep_reduce (c b1 b2 b3 : UInt8) (v1 v2 v3 v4 : Bool) :
    modelStep c b1 b2 b3 v1 v2 v3 v4 =
      if c ≤ 0x7f then v1
      else if c ≥ 0xc2 && c ≤ 0xdf then isCont b1 && !cpRejected 1 (fold6 (c &&& 0x1f).toNat b1) && v2
      else if c ≥ 0xe0 && c ≤ 0xef then
        (isCont b1 && !cpRejected 2 ((fold6 (c &&& 0x0f).toNat b1) * 64)) && isCont b2 && v3
      else if c ≥ 0xf0 && c ≤ 0xf4 then
        (isCont b1 && !cpRejected 3 ((fold6 (c &&& 0x07).toNat b1) * 64 * 64)) && isCont b2 &&
          isCont b3 && v4
      else false := by
  simp only [modelStep, rej3_reduce, rej4_reduce]
  cases isCont b1 <;> cases isCont b2 <;> cases isCont b3 <;> simp

/-- The lead-octet classes of the two dispatches. -/
theorem lead_class : ∀ c : UInt8,
    (c ≤ 0x7f) ∨
    (decide (c ≤ 0x7f) = false ∧ (c ≥ 0xc2 && c ≤ 0xdf) = false ∧ (c ≥ 0xe0 && c ≤ 0xef) = false ∧
      (c ≥ 0xf0 && c ≤ 0xf4) = false ∧ inRange 0xc2 0xdf c = false ∧ (c == 0xe0) = false ∧
      (inRange 0xe1 0xec c || inRange 0xee 0xef c) = false ∧ (c == 0xed) = false ∧
      (c == 0xf0) = false ∧ inRange 0xf1 0xf3 c = false ∧ (c == 0xf4) = false) ∨
    (decide (c ≤ 0x7f) = false ∧ (c ≥ 0xc2 && c ≤ 0xdf) = true ∧ inRange 0xc2 0xdf c = true) ∨
    (decide (c ≤ 0x7f) = false ∧ (c ≥ 0xc2 && c ≤ 0xdf) = false ∧ (c ≥ 0xe0 && c ≤ 0xef) = true ∧
      inRange 0xc2 0xdf c = false) ∨
    (decide (c ≤ 0x7f) = false ∧ (c ≥ 0xc2 && c ≤ 0xdf) = false ∧ (c ≥ 0xe0 && c ≤ 0xef) = false ∧
      (c ≥ 0xf0 && c ≤ 0xf4) = true ∧ inRange 0xc2 0xdf c = false ∧ (c == 0xe0) = false ∧
      (inRange 0xe1 0xec c || inRange 0xee 0xef c) = false ∧ (c == 0xed) = false) :=
  uint8_forall (by decide +kernel)

theorem step_eq (c b1 b2 b3 : UInt8) (v1 v2 v3 v4 : Bool) :
    modelStep c b1 b2 b3 v1 v2 v3 v4 = specStep c b1 b2 b3 v1 v2 v3 v4 := by
  rw [modelStep_reduce]
  unfold specStep
  rcases lead_class c with h | ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ | ⟨h1, h2, h3⟩ |
    ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩
  · simp [h]
  · simp only [decide_eq_false_iff_not] at h1
    simp [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11]
  · simp only [decide_eq_false_iff_not] at h1
    simp only [h1, h2, h3, ↓reduceIte, isCont_eq, lead2 c b1 h2, Bool.not_false, Bool.and_true]
  · simp only [decide_eq_false_iff_not] at h1
    rw [lead3' c b1 h3]
    simp only [h1, h2, h3, h4, ↓reduceIte, Bool.false_eq_true, isCont_eq]
    have hr := spec3_regroup c h3
    rcases hr.1 with he | hm | hd
    · simp [he]
    · have he : (c == 0xe0) = false := by revert hm; rw [hr.2]; cases (c == 0xe0) <;> simp
      have hd : (c == 0xed) = false := by revert hm; rw [hr.2]; cases (c == 0xed) <;> simp
      simp [he, hd, hm]
    · have he : (c == 0xe0) = false := by
        cases h' : (c == 0xe0)
        · rfl
        · simp only [beq_iff_eq] at h' hd; subst h'; simp at hd
      have hm : (inRange 0xe1 0xec c || inRange 0xee 0xef c) = false := by rw [hr.2, hd, he]; rfl
      simp only [he, hd, hm, Bool.false_eq_true, ↓reduceIte]
  · simp only [decide_eq_false_iff_not] at h1
    rw [lead4' c b1 h4]
    simp only [h1, h2, h3, h4, h5, h6, h7, h8, ↓reduceIte, Bool.false_eq_true,
      isCont_eq, spec4_regroup c h4]
    cases h9 : (c == 0xf0) <;> cases h10 : (c == 0xf4) <;> simp

/-- The decoder's UTF-8 validator is RFC 3629 well-formedness. -/
theorem isValidUtf8_eq : ∀ s, isValidUtf8 s = utf8Valid s
  | [] => rfl
  | [c] => by
    revert c
    refine uint8_forall ?_
    decide +kernel
  | [c, b1] => by
    have := step_eq c b1 0 0 (utf8Valid [b1]) true false false
    rw [isValidUtf8.eq_def, utf8Valid.eq_def]
    simp only []
    rw [isValidUtf8_eq [b1], show isValidUtf8 [] = true from rfl, show utf8Valid [] = true from rfl]
    simp only [modelStep, specStep, Bool.and_false, Bool.and_true] at this
    simpa only [Bool.and_false, Bool.and_true] using this
  | [c, b1, b2] => by
    have := step_eq c b1 b2 0 (utf8Valid [b1, b2]) (utf8Valid [b2]) true false
    rw [isValidUtf8.eq_def, utf8Valid.eq_def]
    simp only []
    rw [isValidUtf8_eq [b1, b2], isValidUtf8_eq [b2], show isValidUtf8 [] = true from rfl,
      show utf8Valid [] = true from rfl]
    simp only [modelStep, specStep, Bool.and_false, Bool.and_true] at this
    simpa only [Bool.and_false, Bool.and_true] using this
  | c :: b1 :: b2 :: b3 :: r => by
    have := step_eq c b1 b2 b3 (isValidUtf8 (b1 :: b2 :: b3 :: r)) (isValidUtf8 (b2 :: b3 :: r))
      (isValidUtf8 (b3 :: r)) (isValidUtf8 r)
    rw [isValidUtf8_eq (b1 :: b2 :: b3 :: r), isValidUtf8_eq (b2 :: b3 :: r),
      isValidUtf8_eq (b3 :: r), isValidUtf8_eq r] at this
    simp only [modelStep, specStep] at this
    rw [isValidUtf8.eq_def, utf8Valid.eq_def]
    simp only []
    rw [isValidUtf8_eq (b1 :: b2 :: b3 :: r), isValidUtf8_eq (b2 :: b3 :: r),
      isValidUtf8_eq (b3 :: r), isValidUtf8_eq r]
    exact this

end StructuredFields.Proxygen.Rfc9651

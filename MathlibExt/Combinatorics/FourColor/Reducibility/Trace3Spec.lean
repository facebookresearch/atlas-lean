/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.FourColor.Reducibility.TraceSets
public import MathlibExt.Combinatorics.FourColor.Reducibility.Bits
public import MathlibExt.Combinatorics.FourColor.Reducibility.Kempe
import Mathlib.Tactic

/-!
# Semantics of the bit-parallel trace sets

The base-3 bitsets of `Trace3` compute the ring trace sets of construction programs: each
construction step on bitsets (`Trace3.step`) maps the traces it represents to their images under
the trace transformer `cpcolor1Step`, digit swaps and dead-digit removal keep the traces, and the
canonical digit order puts ring position `i` in digit `i`.

The proofs track each set bit as a base-3 index: a masked shift by `up - down` moves the indices
with prescribed digits to the indices whose digits are changed accordingly (`setDigit`).

## Main results

* `MetaMathlibExt.FourColor.Trace3.step_spec`: one step on well-formed bitsets computes
  `cpcolor1Set`.
* `MetaMathlibExt.FourColor.Trace3.ofProg_traces`: `ofProg cp` represents `progTraces cp`.
* `MetaMathlibExt.FourColor.Trace3.ofProg_canonical`: `ofProg cp` is in canonical digit order
  and has no bit at or beyond `3 ^ D`.
* `MetaMathlibExt.FourColor.Trace3.progTraces_valid`: program traces sum to `c0` and avoid `c0`.
* `MetaMathlibExt.FourColor.Trace3.tracesB_dropLast`: `Kempe.dropLast` of a canonical trace set
  of such traces represents the same traces.
-/

@[expose] public section

namespace MetaMathlibExt.FourColor

namespace Trace3

open Nat Color EdgePerm

/-- **Setting a base-3 digit**: `setDigit i q c` replaces digit `q` of `i` by `c`,
`setDigit i q c = i - (i / 3 ^ q % 3) * 3 ^ q + c * 3 ^ q`. -/
def setDigit (i q c : ℕ) : ℕ := i - i / 3 ^ q % 3 * 3 ^ q + c * 3 ^ q

theorem digit_mul_le (i q : ℕ) : i / 3 ^ q % 3 * 3 ^ q ≤ i :=
  (Nat.mul_le_mul_right _ (Nat.mod_le _ _)).trans (Nat.div_mul_le_self i _)

theorem setDigit_add (i q c : ℕ) : setDigit i q c + i / 3 ^ q % 3 * 3 ^ q = i + c * 3 ^ q := by
  have := digit_mul_le i q
  unfold setDigit
  generalize i / 3 ^ q % 3 * 3 ^ q = a at *
  omega

theorem setDigit_eq (i q c : ℕ) :
    setDigit i q c = i % 3 ^ q + 3 ^ q * (c + 3 * (i / 3 ^ q / 3)) := by
  have h1 := setDigit_add i q c
  have h2 := Nat.mod_add_div i (3 ^ q)
  have h3 := Nat.mod_add_div (i / 3 ^ q) 3
  zify at h1 h2 h3 ⊢
  linear_combination h1 - h2 - 3 ^ q * h3

theorem setDigit_mod (i q c : ℕ) : setDigit i q c % 3 ^ q = i % 3 ^ q := by
  rw [setDigit_eq, Nat.add_mul_mod_self_left, Nat.mod_mod]

theorem setDigit_div_self (i q c : ℕ) :
    setDigit i q c / 3 ^ q = c + 3 * (i / 3 ^ q / 3) := by
  rw [setDigit_eq, Nat.add_mul_div_left _ _ (Nat.pow_pos (by norm_num)),
    Nat.div_eq_of_lt (Nat.mod_lt _ (Nat.pow_pos (by norm_num))), Nat.zero_add]

theorem setDigit_div {c : ℕ} (hc : c < 3) (i : ℕ) {q p : ℕ} (hp : q < p) :
    setDigit i q c / 3 ^ p = i / 3 ^ p := by
  have e : 3 ^ p = 3 ^ q * (3 * 3 ^ (p - q - 1)) := by
    rw [← Nat.pow_succ', ← Nat.pow_add]; congr 1; omega
  rw [e, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul,
    ← Nat.div_div_eq_div_mul, setDigit_div_self]
  congr 1
  omega

theorem digit_mod_pow (n : ℕ) {q p : ℕ} (hp : p < q) : n % 3 ^ q / 3 ^ p % 3 = n / 3 ^ p % 3 := by
  have e : 3 ^ q = 3 ^ p * 3 ^ (q - p) := by rw [← Nat.pow_add]; congr 1; omega
  rw [e, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self 3 (by omega))]

theorem digit_of_mod_eq {i j q p : ℕ} (h : i % 3 ^ q = j % 3 ^ q) (hp : p < q) :
    i / 3 ^ p % 3 = j / 3 ^ p % 3 := by
  rw [← digit_mod_pow i hp, ← digit_mod_pow j hp, h]

/-- Digits of `setDigit`. -/
theorem digit_setDigit {c : ℕ} (hc : c < 3) (i q p : ℕ) :
    setDigit i q c / 3 ^ p % 3 = if p = q then c else i / 3 ^ p % 3 := by
  split_ifs with h
  · subst h; rw [setDigit_div_self]; omega
  · rcases Nat.lt_or_gt_of_ne h with h | h
    · exact digit_of_mod_eq (setDigit_mod i q c) h
    · rw [setDigit_div hc i h]

theorem lt_pow_iff_div {i D : ℕ} : i < 3 ^ D ↔ i / 3 ^ D = 0 := by
  rw [Nat.div_eq_zero_iff_lt (Nat.pow_pos (by norm_num))]

theorem setDigit_lt {i D q c : ℕ} (hi : i < 3 ^ D) (hq : q < D) (hc : c < 3) :
    setDigit i q c < 3 ^ D := by
  rw [lt_pow_iff_div] at hi ⊢; rwa [setDigit_div hc i hq]

theorem setDigit_self (i q : ℕ) : setDigit i q (i / 3 ^ q % 3) = i := by
  have := setDigit_add i q (i / 3 ^ q % 3)
  omega

theorem setDigit_setDigit {c : ℕ} (hc : c < 3) (i q d : ℕ) :
    setDigit (setDigit i q c) q d = setDigit i q d := by
  have h1 := setDigit_add i q c
  have h2 := setDigit_add (setDigit i q c) q d
  have h3 := setDigit_add i q d
  rw [digit_setDigit hc, ite_eq_left rfl] at h2
  omega

theorem digit_eq_zero_of_lt {i D : ℕ} (hi : i < 3 ^ D) {p : ℕ} (hp : D ≤ p) :
    i / 3 ^ p % 3 = 0 := by
  rw [Nat.div_eq_of_lt (hi.trans_le (Nat.pow_le_pow_right (by norm_num) hp))]

/-- Indices with the same digits are equal. -/
theorem eq_of_digits {D i j : ℕ} (hi : i < 3 ^ D) (hj : j < 3 ^ D)
    (h : ∀ p < D, i / 3 ^ p % 3 = j / 3 ^ p % 3) : i = j := by
  induction D generalizing i j with
  | zero => simp at hi hj; omega
  | succ D ih =>
    have h0 := h 0 (by omega)
    simp only [pow_zero, Nat.div_one] at h0
    have : i / 3 = j / 3 := by
      apply ih
      · rw [pow_succ] at hi; omega
      · rw [pow_succ] at hj; omega
      · intro p hp
        have := h (p + 1) (by omega)
        rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
    omega

/-- Shifts by a signed amount. -/
theorem testBit_shiftBy (x up down j : ℕ) :
    (shiftBy x up down).testBit j = (decide (up ≤ j + down) && x.testBit (j + down - up)) := by
  unfold shiftBy
  split_ifs with h
  · rw [Nat.testBit_shiftLeft]
    congr 1
    · simp only [decide_eq_decide]; omega
    · congr 1; omega
  · rw [Nat.testBit_shiftRight]
    simp only [show up ≤ j + down by omega, decide_true, Bool.true_and]
    congr 1; omega

theorem testBit_shift_dmask {D q a : ℕ} (hq : q < D) (ha : a < 3) (vec up down j : ℕ) :
    (shiftBy (vec &&& dmask D q a) up down).testBit j = true ↔
      ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q % 3 = a ∧ j + down = i + up := by
  rw [testBit_shiftBy, Nat.testBit_and, Bits.testBit_dmask hq ha]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩; exact ⟨_, h2, h3, h4, by omega⟩
  · rintro ⟨i, h2, h3, h4, h5⟩
    have : j + down - up = i := by omega
    rw [this]; exact ⟨by omega, h2, h3, h4⟩

theorem testBit_sel2 {D q a t b : ℕ} (hq : q < D) (ha : a < 3) (ht : t < D) (hb : b < 3)
    (vec j : ℕ) :
    (sel2 D vec q a t b).testBit j = true ↔
      vec.testBit j = true ∧ j < 3 ^ D ∧ j / 3 ^ q % 3 = a ∧ j / 3 ^ t % 3 = b := by
  unfold sel2
  rw [Nat.testBit_and, Nat.testBit_and, Bits.testBit_dmask hq ha, Bits.testBit_dmask ht hb]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  tauto

theorem testBit_shift_sel2 {D q a t b : ℕ} (hq : q < D) (ha : a < 3) (ht : t < D) (hb : b < 3)
    (vec up down j : ℕ) :
    (shiftBy (sel2 D vec q a t b) up down).testBit j = true ↔
      ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q % 3 = a ∧ i / 3 ^ t % 3 = b ∧
        j + down = i + up := by
  rw [testBit_shiftBy]
  simp only [Bool.and_eq_true, decide_eq_true_eq, testBit_sel2 hq ha ht hb]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨_, h2, h3, h4, h5, by omega⟩
  · rintro ⟨i, h2, h3, h4, h5, h6⟩
    have : j + down - up = i := by omega
    rw [this]; exact ⟨by omega, h2, h3, h4, h5⟩

/-- Bits of a fold of unions. -/
theorem testBit_foldl {α : Type*} (g : ℕ → α → ℕ) (P : α → Prop) (j : ℕ) :
    ∀ (l : List α), (∀ acc, ∀ e ∈ l, (g acc e).testBit j = true ↔ acc.testBit j = true ∨ P e) →
      ∀ a : ℕ, (l.foldl g a).testBit j = true ↔ a.testBit j = true ∨ ∃ e ∈ l, P e
  | [], _, a => by simp
  | e :: l, hg, a => by
    rw [List.foldl_cons, testBit_foldl g P j l (fun acc e he => hg acc e (by simp [he])),
      hg a e (by simp)]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

theorem mem_range3 {e : ℕ} : e ∈ [0, 1, 2] ↔ e < 3 := by
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- Moving two digits by a shift. -/
theorem move2 {i j q t a b c d up down : ℕ} (hqt : q ≠ t) (ha : i / 3 ^ q % 3 = a)
    (hb : i / 3 ^ t % 3 = b) (hc : c < 3) (hdown : down = a * 3 ^ q + b * 3 ^ t)
    (hup : up = c * 3 ^ q + d * 3 ^ t) :
    j + down = i + up ↔ j = setDigit (setDigit i q c) t d := by
  have h1 := setDigit_add i q c
  have h2 := setDigit_add (setDigit i q c) t d
  simp only [digit_setDigit hc, Ne.symm hqt, ↓reduceIte, hb] at h2
  rw [ha] at h1
  subst hdown hup
  omega

/-- Moving one digit by a shift. -/
theorem move1 {i j q a c up down : ℕ} (ha : i / 3 ^ q % 3 = a) (hdown : down = a * 3 ^ q)
    (hup : up = c * 3 ^ q) : j + down = i + up ↔ j = setDigit i q c := by
  have h1 := setDigit_add i q c
  rw [ha] at h1
  subst hdown hup
  omega

/-- **Well-formed trace sets**: the position map `pi` has no duplicates, has `D` entries, all
below `D`, and every set bit of `vec` is below `3 ^ D`. -/
def Wf (s : St) : Prop :=
  s.pi.Nodup ∧ (∀ p ∈ s.pi, p < s.D) ∧ s.pi.length = s.D ∧
    ∀ j, s.vec.testBit j = true → j < 3 ^ s.D

theorem decode_congr {pi : List ℕ} {i j : ℕ} (h : ∀ q ∈ pi, j / 3 ^ q % 3 = i / 3 ^ q % 3) :
    decode pi j = decode pi i :=
  List.map_congr_left fun q hq => by rw [h q hq]

theorem decode_setDigit {pi : List ℕ} {q c : ℕ} (hc : c < 3) (hq : q ∉ pi) (i : ℕ) :
    decode pi (setDigit i q c) = decode pi i :=
  decode_congr fun p hp => by
    simp only [digit_setDigit hc, ne_of_mem_of_not_mem hp hq, ↓reduceIte]

theorem decode_cons (q : ℕ) (pi : List ℕ) (i : ℕ) :
    decode (q :: pi) i = ofDigit (i / 3 ^ q % 3) :: decode pi i := rfl

theorem length_decode (pi : List ℕ) (i : ℕ) : (decode pi i).length = pi.length :=
  List.length_map _

theorem digit_lt_three (i q : ℕ) : i / 3 ^ q % 3 < 3 := Nat.mod_lt _ (by norm_num)

theorem ofDigit_inj {a b : ℕ} (ha : a < 3) (hb : b < 3) : ofDigit a = ofDigit b ↔ a = b := by
  interval_cases a <;> interval_cases b <;> simp [ofDigit]

/-- **Traces of a bitset described by an index relation**: if the set bits of `s'` are the
`R`-images of the set bits of `s`, and the `R`-images of each index decode to the step images
of its trace, then `s'` holds the step images of the traces of `s`. -/
theorem traces_of_rel {s s' : St} (R : ℕ → ℕ → Prop) (st : CpStep)
    (hbit : ∀ j, s'.vec.testBit j = true ↔ ∃ i, s.vec.testBit i = true ∧ i < 3 ^ s.D ∧ R i j)
    (hlt : ∀ i j, i < 3 ^ s.D → R i j → j < 3 ^ s'.D)
    (himg : ∀ i, i < 3 ^ s.D →
      ∀ et, et ∈ cpcolor1Step st (decode s.pi i) ↔ ∃ j, R i j ∧ et = decode s'.pi j) :
    s'.traces = cpcolor1Set st s.traces := by
  ext et'
  simp only [St.traces, cpcolor1Set, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨j, -, hb, rfl⟩
    obtain ⟨i, hi, hilt, hR⟩ := (hbit j).1 hb
    exact ⟨_, ⟨i, hilt, hi, rfl⟩, (himg i hilt _).2 ⟨j, hR, rfl⟩⟩
  · rintro ⟨_, ⟨i, hilt, hi, rfl⟩, hm⟩
    obtain ⟨j, hR, rfl⟩ := (himg i hilt _).1 hm
    exact ⟨j, hlt i j hilt hR, (hbit j).2 ⟨i, hi, hilt, hR⟩, rfl⟩

theorem bits_of_rel {s s' : St} (R : ℕ → ℕ → Prop)
    (hbit : ∀ j, s'.vec.testBit j = true → ∃ i, s.vec.testBit i = true ∧ i < 3 ^ s.D ∧ R i j)
    (hlt : ∀ i j, i < 3 ^ s.D → R i j → j < 3 ^ s'.D) :
    ∀ j, s'.vec.testBit j = true → j < 3 ^ s'.D := fun j hj => by
  obtain ⟨i, -, hi, hR⟩ := hbit j hj
  exact hlt i j hi hR

theorem traces_zero (pi : List ℕ) (D : ℕ) : (⟨0, pi, D⟩ : St).traces = ∅ := by
  ext; simp [St.traces]

/-! ### Digit swaps -/

/-- **Swapping two digits of an index**: `swapIdx q t i` exchanges digits `q` and `t` of `i`,
`swapIdx q t i = setDigit (setDigit i q (i / 3 ^ t % 3)) t (i / 3 ^ q % 3)`. -/
def swapIdx (q t i : ℕ) : ℕ := setDigit (setDigit i q (i / 3 ^ t % 3)) t (i / 3 ^ q % 3)

theorem digit_swapIdx {q t : ℕ} (hqt : q ≠ t) (i p : ℕ) :
    swapIdx q t i / 3 ^ p % 3 =
      if p = q then i / 3 ^ t % 3 else if p = t then i / 3 ^ q % 3 else i / 3 ^ p % 3 := by
  unfold swapIdx
  rw [digit_setDigit (digit_lt_three _ _), digit_setDigit (digit_lt_three _ _)]
  by_cases h1 : p = q
  · subst h1; simp [hqt]
  · simp [h1]

theorem swapIdx_lt {D q t i : ℕ} (hq : q < D) (ht : t < D) (hi : i < 3 ^ D) :
    swapIdx q t i < 3 ^ D :=
  setDigit_lt (setDigit_lt hi hq (digit_lt_three _ _)) ht (digit_lt_three _ _)

theorem testBit_swapDigits {D q t : ℕ} (hq : q < D) (ht : t < D) (hqt : q ≠ t) (vec j : ℕ) :
    (swapDigits D vec q t).testBit j = true ↔
      ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ j = swapIdx q t i := by
  unfold swapDigits
  rw [testBit_foldl _ (fun a => ∃ b ∈ [0, 1, 2], ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧
      i / 3 ^ q % 3 = a ∧ i / 3 ^ t % 3 = b ∧ j + (a * 3 ^ q + b * 3 ^ t) =
        i + (b * 3 ^ q + a * 3 ^ t)) j]
  · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
    constructor
    · rintro ⟨a, -, b, -, i, hb, hi, ha, hb', he⟩
      refine ⟨i, hb, hi, ?_⟩
      rw [move2 hqt ha hb' (by rw [← hb']; exact digit_lt_three _ _) rfl rfl] at he
      rw [he, swapIdx, ha, hb']
    · rintro ⟨i, hb, hi, rfl⟩
      refine ⟨_, mem_range3.2 (digit_lt_three i q), _, mem_range3.2 (digit_lt_three i t),
        i, hb, hi, rfl, rfl, ?_⟩
      rw [move2 hqt rfl rfl (digit_lt_three _ _) rfl rfl]
      rfl
  · intro acc a ha
    rw [testBit_foldl _ (fun b => ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧
      i / 3 ^ q % 3 = a ∧ i / 3 ^ t % 3 = b ∧ j + (a * 3 ^ q + b * 3 ^ t) =
        i + (b * 3 ^ q + a * 3 ^ t)) j]
    intro acc' b hb
    rw [Nat.testBit_or, Bool.or_eq_true,
      testBit_shift_sel2 hq (mem_range3.1 ha) ht (mem_range3.1 hb)]

theorem decode_swapIdx {pi : List ℕ} {q t : ℕ} (hqt : q ≠ t) (i : ℕ) :
    decode (pi.map fun e => if e = q then t else if e = t then q else e) (swapIdx q t i) =
      decode pi i := by
  unfold decode
  rw [List.map_map]
  refine List.map_congr_left fun p _ => ?_
  simp only [Function.comp_apply]
  congr 1
  rw [digit_swapIdx hqt]
  by_cases h1 : p = q
  · subst h1; simp [hqt.symm]
  · by_cases h2 : p = t
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem traces_swap {vec D q t : ℕ} {pi : List ℕ} (hq : q < D) (ht : t < D) (hqt : q ≠ t) :
    (⟨swapDigits D vec q t, pi.map (fun e => if e = q then t else if e = t then q else e), D⟩ :
      St).traces = (⟨vec, pi, D⟩ : St).traces := by
  ext et
  simp only [St.traces, Set.mem_ofPred_eq, testBit_swapDigits hq ht hqt]
  constructor
  · rintro ⟨j, -, ⟨i, hb, hi, rfl⟩, rfl⟩
    exact ⟨i, hi, hb, decode_swapIdx (pi := pi) hqt i⟩
  · rintro ⟨i, hi, hb, rfl⟩
    exact ⟨_, swapIdx_lt hq ht hi, ⟨i, hb, hi, rfl⟩, (decode_swapIdx (pi := pi) hqt i).symm⟩

theorem traces_of_bits_lt {vec D D' : ℕ} {pi : List ℕ} (h : D' ≤ D)
    (hbits : ∀ j, vec.testBit j = true → j < 3 ^ D') :
    (⟨vec, pi, D'⟩ : St).traces = (⟨vec, pi, D⟩ : St).traces := by
  ext et
  simp only [St.traces, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨i, hi, hb, rfl⟩
    exact ⟨i, hi.trans_le (Nat.pow_le_pow_right (by norm_num) h), hb, rfl⟩
  · rintro ⟨i, -, hb, rfl⟩
    exact ⟨i, hbits i hb, hb, rfl⟩

theorem lt_of_digit_top {j D : ℕ} (hD : 0 < D) (hj : j < 3 ^ D) (h : j / 3 ^ (D - 1) % 3 = 0) :
    j < 3 ^ (D - 1) := by
  have e : 3 ^ D = 3 ^ (D - 1) * 3 := by rw [← Nat.pow_succ]; congr 1; omega
  have : j / 3 ^ (D - 1) < 3 := Nat.div_lt_of_lt_mul (e ▸ hj)
  rw [lt_pow_iff_div]
  generalize j / 3 ^ (D - 1) = x at *
  omega

theorem relabel_eq_map {pi : List ℕ} {q t : ℕ} (hq : q ∉ pi) :
    relabel pi t q = pi.map (fun e => if e = q then t else if e = t then q else e) :=
  List.map_congr_left fun e he => by simp [ne_of_mem_of_not_mem he hq]

/-- **Removing a dead digit**: `dropDigit` keeps the traces, shortens the index range by one
digit, and keeps the position map well formed. -/
theorem dropDigit_spec {s : St} {q : ℕ} (hnd : s.pi.Nodup) (hlt : ∀ p ∈ s.pi, p < s.D)
    (hq : q < s.D) (hqn : q ∉ s.pi)
    (hbits : ∀ j, s.vec.testBit j = true → j < 3 ^ s.D ∧ j / 3 ^ q % 3 = 0) :
    (dropDigit s q).D = s.D - 1 ∧ (dropDigit s q).pi.Nodup ∧
      (∀ p ∈ (dropDigit s q).pi, p < (dropDigit s q).D) ∧
      (dropDigit s q).pi.length = s.pi.length ∧
      (∀ p ∈ (dropDigit s q).pi, p ∈ s.pi ∨ p = q) ∧
      (dropDigit s q).traces = s.traces ∧
      ∀ j, (dropDigit s q).vec.testBit j = true → j < 3 ^ (dropDigit s q).D ∧
        ∃ i, s.vec.testBit i = true ∧ ∀ p, p ≠ q → p ≠ s.D - 1 → j / 3 ^ p % 3 = i / 3 ^ p % 3 := by
  obtain ⟨vec, pi, D⟩ := s
  simp only at hnd hlt hq hqn hbits ⊢
  have hD : 0 < D := by omega
  simp only [dropDigit]
  split_ifs with h <;> dsimp only
  · have hb' : ∀ j, vec.testBit j = true → j < 3 ^ (D - 1) := fun j hj =>
      lt_of_digit_top hD (hbits j hj).1 (h ▸ (hbits j hj).2)
    refine ⟨rfl, hnd, fun p hp => ?_, rfl, fun p hp => Or.inl hp, ?_, fun j hj => ⟨hb' j hj, j, hj,
      fun _ _ _ => rfl⟩⟩
    · have := hlt p hp; have := ne_of_mem_of_not_mem hp hqn; omega
    · exact traces_of_bits_lt (by omega) hb'
  · have ht : D - 1 < D := by omega
    have hsw : ∀ j, (swapDigits D vec q (D - 1)).testBit j = true → j < 3 ^ (D - 1) ∧
        ∃ i, vec.testBit i = true ∧ ∀ p, p ≠ q → p ≠ D - 1 → j / 3 ^ p % 3 = i / 3 ^ p % 3 := by
      intro j hj
      obtain ⟨i, hb, hi, rfl⟩ := (testBit_swapDigits hq ht h vec j).1 hj
      refine ⟨lt_of_digit_top hD (swapIdx_lt hq ht hi) ?_, i, hb, fun p h1 h2 => ?_⟩
      · rw [digit_swapIdx h]; simp [Ne.symm h, (hbits i hb).2]
      · rw [digit_swapIdx h]; simp [h1, h2]
    refine ⟨rfl, ?_, ?_, List.length_map _, ?_, ?_, hsw⟩
    · refine List.Nodup.map_on (fun x hx y hy hxy => ?_) hnd
      have := ne_of_mem_of_not_mem hx hqn; have := ne_of_mem_of_not_mem hy hqn
      split_ifs at hxy <;> omega
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      have := hlt e he
      split_ifs <;> omega
    · intro p hp
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      split_ifs
      · exact Or.inr rfl
      · exact Or.inl he
    · rw [relabel_eq_map hqn, traces_of_bits_lt (D := D) (Nat.sub_le D 1) fun j hj => (hsw j hj).1,
        traces_swap hq ht h]

/-! ### Canonical digit order -/

/-- **One step of `canon`**: if ring position `i` is stored in digit `d ≠ i`, swap digits `i`
and `d` (in the bitset and in the position map). -/
def canonStep (s : St) (i : ℕ) : St :=
  match s.pi[i]? with
  | some d =>
    if d = i then s else ⟨swapDigits s.D s.vec i d, s.pi.map fun e =>
      if e = i then d else if e = d then i else e, s.D⟩
  | none => s

theorem canon_eq (s : St) : canon s = (List.range s.pi.length).foldl canonStep s := rfl

theorem canonStep_spec {s : St} {k : ℕ} (hw : Wf s) (hk : k < s.pi.length)
    (hfix : ∀ m < k, s.pi[m]? = some m) :
    Wf (canonStep s k) ∧ (canonStep s k).D = s.D ∧ (canonStep s k).pi.length = s.pi.length ∧
      (canonStep s k).traces = s.traces ∧ ∀ m < k + 1, (canonStep s k).pi[m]? = some m := by
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  have hget : s.pi[k]? = some s.pi[k] := List.getElem?_eq_getElem hk
  unfold canonStep
  rw [hget]
  simp only
  split_ifs with hdk
  · refine ⟨⟨hnd, hlt, hlen, hbits⟩, rfl, rfl, rfl, fun m hm => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
    · exact hfix m hm
    · rw [hget, hdk]
  · obtain ⟨vec, pi, D⟩ := s
    simp only at hnd hlt hlen hbits hk hfix hget hdk
    set d := pi[k]
    have hdD : d < D := hlt d (List.getElem_mem hk)
    have hkD : k < D := hlen ▸ hk
    have hinv : Function.Involutive fun e => if e = k then d else if e = d then k else e := by
      intro e; dsimp only; split_ifs <;> omega
    refine ⟨⟨hnd.map hinv.injective, fun p hp => ?_, (List.length_map _).trans hlen,
      fun j hj => ?_⟩, rfl, List.length_map _, traces_swap hkD hdD (Ne.symm hdk), fun m hm => ?_⟩
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hp
      have := hlt e he
      dsimp only; split_ifs <;> omega
    · obtain ⟨i, -, hi, rfl⟩ := (testBit_swapDigits hkD hdD (Ne.symm hdk) vec j).1 hj
      exact swapIdx_lt hkD hdD hi
    · rw [List.getElem?_map]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
      · have hmd : m ≠ d := by
          intro hmd
          have hm' : m < pi.length := by omega
          have := hfix m hm
          rw [List.getElem?_eq_getElem hm', Option.some_inj] at this
          have h2 : pi[k] = pi[m] := by rw [this]; exact hmd.symm
          rw [hnd.getElem_inj_iff] at h2
          omega
        rw [hfix m hm]
        simp [hmd, show m ≠ k by omega]
      · rw [hget]
        simp [hdk]

theorem canon_spec {s : St} (hw : Wf s) :
    Wf (canon s) ∧ (canon s).D = s.D ∧ (canon s).traces = s.traces ∧
      (canon s).pi = List.range (canon s).D := by
  rw [canon_eq]
  have key : ∀ k ≤ s.pi.length, let s' := (List.range k).foldl canonStep s
      Wf s' ∧ s'.D = s.D ∧ s'.pi.length = s.pi.length ∧ s'.traces = s.traces ∧
        ∀ m < k, s'.pi[m]? = some m := by
    intro k
    induction k with
    | zero => intro _; exact ⟨hw, rfl, rfl, rfl, fun m hm => absurd hm (Nat.not_lt_zero _)⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2, h3, h4, h5⟩ := ih (by omega)
      simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨g1, g2, g3, g4, g5⟩ := canonStep_spec h1 (by omega) h5
      exact ⟨g1, g2.trans h2, g3.trans h3, g4.trans h4, g5⟩
  obtain ⟨h1, h2, h3, h4, h5⟩ := key _ le_rfl
  refine ⟨h1, h2, h4, List.ext_getElem? fun m => ?_⟩
  have hlen : ((List.range s.pi.length).foldl canonStep s).pi.length = s.pi.length := h3
  by_cases hm : m < s.pi.length
  · rw [h5 m hm, List.getElem?_range (by rw [← h1.2.2.1, hlen]; exact hm)]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by
      rw [List.length_range, ← h1.2.2.1, hlen]; omega)]

/-! ### Colours of digits -/

theorem e231_ofDigit {a : ℕ} (ha : a < 3) : e231 (ofDigit a) = ofDigit ((a + 1) % 3) := by
  interval_cases a <;> rfl

theorem e312_ofDigit {a : ℕ} (ha : a < 3) : e312 (ofDigit a) = ofDigit ((a + 2) % 3) := by
  interval_cases a <;> rfl

theorem ksum_lt {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) : ksum a b < 3 := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | decide

theorem ofDigit_add {a b : ℕ} (ha : a < 3) (hb : b < 3) (hab : a ≠ b) :
    ofDigit a + ofDigit b = ofDigit (ksum a b) := by
  interval_cases a <;> interval_cases b <;> first | exact absurd rfl hab | decide

theorem decode_setDigit2 {q t c d : ℕ} {rest : List ℕ} (hqt : q ≠ t) (hc : c < 3) (hd : d < 3)
    (hq : q ∉ rest) (ht : t ∉ rest) (i : ℕ) :
    decode (q :: t :: rest) (setDigit (setDigit i q c) t d) =
      ofDigit c :: ofDigit d :: decode rest i := by
  rw [decode_cons, decode_cons, decode_setDigit hd ht, decode_setDigit hc hq,
    digit_setDigit hd, digit_setDigit hd, digit_setDigit hc]
  simp [hqt]

theorem pow_lt_pow_succ (D : ℕ) : 3 ^ D < 3 ^ (D + 1) :=
  Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self D)

/-! ### Rotations -/

theorem rot_perm {α : Type*} (n : ℕ) (l : List α) : (rot n l).Perm l := by
  have := List.perm_append_comm (l₁ := l.drop n) (l₂ := l.take n)
  rwa [List.take_append_drop] at this

theorem decode_rot (n : ℕ) (pi : List ℕ) (i : ℕ) : decode (rot n pi) i = rot n (decode pi i) := by
  simp [decode, rot, List.map_drop, List.map_take]

theorem wf_of_perm {s s' : St} (hw : Wf s) (hp : s'.pi.Perm s.pi) (hD : s'.D = s.D)
    (hv : s'.vec = s.vec) : Wf s' := by
  obtain ⟨h1, h2, h3, h4⟩ := hw
  exact ⟨hp.nodup_iff.2 h1, fun p h => hD ▸ h2 p (hp.mem_iff.1 h), hp.length_eq.trans (hD ▸ h3),
    fun j hj => hD ▸ h4 j (hv ▸ hj)⟩

theorem traces_same_index {s s' : St} (st : CpStep) (hw : Wf s) (hv : s'.vec = s.vec)
    (hD : s'.D = s.D)
    (himg : ∀ i, i < 3 ^ s.D → cpcolor1Step st (decode s.pi i) = [decode s'.pi i]) :
    s'.traces = cpcolor1Set st s.traces :=
  traces_of_rel (fun i j => j = i) st
    (fun j => ⟨fun h => ⟨j, hv ▸ h, hw.2.2.2 j (hv ▸ h), rfl⟩, fun ⟨_, h, _, e⟩ => e ▸ hv ▸ h⟩)
    (fun _ _ hi e => e ▸ hD ▸ hi)
    (fun i hi et => by rw [himg i hi]; simp)

theorem step_rot_spec {s : St} (hw : Wf s) (n : ℕ) :
    Wf (step s (.r n)) ∧ (step s (.r n)).traces = cpcolor1Set (.r n) s.traces :=
  ⟨wf_of_perm hw (rot_perm _ _) rfl rfl, traces_same_index _ hw rfl rfl fun i _ => by
    simp only [cpcolor1Step, step, decode_rot]⟩

theorem step_rot'_spec {s : St} (hw : Wf s) :
    Wf (step s .r') ∧ (step s .r').traces = cpcolor1Set .r' s.traces := by
  by_cases h : s.pi.length ≤ 1
  · have e : step s .r' = ⟨0, s.pi, s.D⟩ := by simp [step, h]
    rw [e, traces_zero]
    refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by simp⟩, ?_⟩
    ext et
    simp only [cpcolor1Set, St.traces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
    rintro ⟨_, ⟨i, -, -, rfl⟩, hm⟩
    simp [cpcolor1Step, length_decode, h] at hm
  · have e : step s .r' = ⟨s.vec, rotr 1 s.pi, s.D⟩ := by simp [step, h]
    rw [e]
    refine ⟨wf_of_perm hw (rot_perm _ _) rfl rfl, traces_same_index _ hw rfl rfl fun i _ => ?_⟩
    simp only [cpcolor1Step, length_decode, h, ↓reduceIte, rotr, decode_rot]

/-! ### The `Y` step -/

theorem stepY_spec {s : St} (hw : Wf s) :
    Wf (step s .y) ∧ (step s .y).traces = cpcolor1Set .y s.traces := by
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  obtain ⟨vec, pi, D⟩ := s
  simp only at hnd hlt hlen hbits
  rcases pi with _ | ⟨q0, rest⟩
  · simp only [List.length_nil] at hlen
    subst hlen
    have e : step ⟨vec, [], 0⟩ .y = ⟨0, [], 0⟩ := rfl
    rw [e, traces_zero]
    refine ⟨⟨List.nodup_nil, by simp, rfl, by simp⟩, ?_⟩
    ext et
    simp only [cpcolor1Set, St.traces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
    rintro ⟨_, ⟨i, -, -, rfl⟩, hm⟩
    simp [cpcolor1Step, decode] at hm
  · rw [List.nodup_cons] at hnd
    have hq0 : q0 < D := hlt q0 (by simp)
    have hDr : D ∉ rest := fun h => by have := hlt D (by simp [h]); omega
    let R : ℕ → ℕ → Prop := fun i j =>
      j = setDigit (setDigit i q0 ((i / 3 ^ q0 % 3 + 1) % 3)) D ((i / 3 ^ q0 % 3 + 2) % 3) ∨
      j = setDigit (setDigit i q0 ((i / 3 ^ q0 % 3 + 2) % 3)) D ((i / 3 ^ q0 % 3 + 1) % 3)
    have mv : ∀ i, i < 3 ^ D → ∀ c d j, c < 3 →
        (j + i / 3 ^ q0 % 3 * 3 ^ q0 = i + (c * 3 ^ q0 + d * 3 ^ D) ↔
          j = setDigit (setDigit i q0 c) D d) := fun i hi c d j hc =>
      move2 (by omega) rfl (digit_eq_zero_of_lt hi le_rfl) hc (by simp) rfl
    have hbit : ∀ j, (step ⟨vec, q0 :: rest, D⟩ .y).vec.testBit j = true ↔
        ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
      intro j
      simp only [step, stepY]
      rw [testBit_foldl _ (fun e1 =>
        (∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧
          j + e1 * 3 ^ q0 = i + ((e1 + 1) % 3 * 3 ^ q0 + (e1 + 2) % 3 * 3 ^ D)) ∨
        (∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧
          j + e1 * 3 ^ q0 = i + ((e1 + 2) % 3 * 3 ^ q0 + (e1 + 1) % 3 * 3 ^ D))) j]
      · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨_, -, ⟨i, hb, hi, rfl, he⟩ | ⟨i, hb, hi, rfl, he⟩⟩
          · exact ⟨i, hb, hi, Or.inl ((mv i hi _ _ j (Nat.mod_lt _ (by norm_num))).1 he)⟩
          · exact ⟨i, hb, hi, Or.inr ((mv i hi _ _ j (Nat.mod_lt _ (by norm_num))).1 he)⟩
        · rintro ⟨i, hb, hi, he | he⟩
          · exact ⟨_, mem_range3.2 (digit_lt_three i q0), Or.inl ⟨i, hb, hi, rfl,
              (mv i hi _ _ j (Nat.mod_lt _ (by norm_num))).2 he⟩⟩
          · exact ⟨_, mem_range3.2 (digit_lt_three i q0), Or.inr ⟨i, hb, hi, rfl,
              (mv i hi _ _ j (Nat.mod_lt _ (by norm_num))).2 he⟩⟩
      · intro acc e he
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
          testBit_shift_dmask hq0 (mem_range3.1 he), testBit_shift_dmask hq0 (mem_range3.1 he),
          or_assoc]
    have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ (D + 1) := by
      rintro i j hi (rfl | rfl) <;>
        exact setDigit_lt ((setDigit_lt hi hq0 (Nat.mod_lt _ (by norm_num))).trans
          (pow_lt_pow_succ D)) (Nat.lt_succ_self D) (Nat.mod_lt _ (by norm_num))
    refine ⟨⟨?_, ?_, ?_, bits_of_rel (s := ⟨vec, q0 :: rest, D⟩) R (fun j h => (hbit j).1 h)
      hlt'⟩, traces_of_rel R .y hbit hlt' fun i hi et => ?_⟩
    · exact List.nodup_cons.2 ⟨by simp [hnd.1]; omega, List.nodup_cons.2 ⟨hDr, hnd.2⟩⟩
    · intro p hp
      simp only [step, stepY, List.mem_cons] at hp ⊢
      rcases hp with rfl | rfl | hp
      · omega
      · omega
      · have := hlt p (by simp [hp]); omega
    · simp only [step, stepY, List.length_cons] at hlen ⊢; omega
    · have h3 := digit_lt_three i q0
      simp only [step, stepY]
      rw [decode_cons]
      simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false, R, or_and_right,
        exists_or, exists_eq_left]
      rw [decode_setDigit2 (by omega) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
          hnd.1 hDr, decode_setDigit2 (by omega) (Nat.mod_lt _ (by norm_num))
          (Nat.mod_lt _ (by norm_num)) hnd.1 hDr, e231_ofDigit h3, e312_ofDigit h3]

theorem zero_spec {s : St} (st : CpStep) (hw : Wf s)
    (hnil : ∀ i, cpcolor1Step st (decode s.pi i) = []) :
    Wf ⟨0, s.pi, s.D⟩ ∧ (⟨0, s.pi, s.D⟩ : St).traces = cpcolor1Set st s.traces := by
  refine ⟨⟨hw.1, hw.2.1, hw.2.2.1, by simp⟩, ?_⟩
  rw [traces_zero]
  ext et
  simp only [cpcolor1Set, St.traces, Set.mem_ofPred_eq, Set.mem_empty_iff_false, false_iff]
  rintro ⟨_, ⟨i, -, -, rfl⟩, hm⟩
  simp [hnil] at hm

/-! ### The `H` step -/

theorem stepH_spec {s : St} (hw : Wf s) :
    Wf (step s .h) ∧ (step s .h).traces = cpcolor1Set .h s.traces := by
  obtain ⟨vec, pi, D⟩ := s
  rcases pi with _ | ⟨q0, _ | ⟨q1, rest⟩⟩
  · exact zero_spec (s := ⟨vec, [], D⟩) .h hw fun _ => rfl
  · exact zero_spec (s := ⟨vec, [q0], D⟩) .h hw fun _ => rfl
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  simp only at hnd hlt hlen hbits
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  have hq0 : q0 < D := hlt q0 (by simp)
  have hq1 : q1 < D := hlt q1 (by simp)
  have hne : q0 ≠ q1 := hnd.1.1
  let R : ℕ → ℕ → Prop := fun i j =>
    (i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3 ∧
      (j = setDigit (setDigit i q0 ((i / 3 ^ q0 % 3 + 1) % 3)) q1 ((i / 3 ^ q0 % 3 + 1) % 3) ∨
       j = setDigit (setDigit i q0 ((i / 3 ^ q0 % 3 + 2) % 3)) q1 ((i / 3 ^ q0 % 3 + 2) % 3))) ∨
    (i / 3 ^ q0 % 3 ≠ i / 3 ^ q1 % 3 ∧
      j = setDigit (setDigit i q0 (i / 3 ^ q1 % 3)) q1 (i / 3 ^ q0 % 3))
  have mv : ∀ i a b c d j, i / 3 ^ q0 % 3 = a → i / 3 ^ q1 % 3 = b → c < 3 →
      (j + (a * 3 ^ q0 + b * 3 ^ q1) = i + (c * 3 ^ q0 + d * 3 ^ q1) ↔
        j = setDigit (setDigit i q0 c) q1 d) := fun i a b c d j ha hb hc =>
    move2 hne ha hb hc rfl rfl
  have m3 : ∀ x, x % 3 < 3 := fun x => Nat.mod_lt _ (by norm_num)
  have hbit : ∀ j, (step ⟨vec, q0 :: q1 :: rest, D⟩ .h).vec.testBit j = true ↔
      ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
    intro j
    simp only [step, stepH]
    rw [testBit_foldl _ (fun e1 => ∃ e2 ∈ [0, 1, 2],
      (e1 = e2 ∧
        ((∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧ i / 3 ^ q1 % 3 = e2 ∧
          j + (e1 * 3 ^ q0 + e1 * 3 ^ q1) =
            i + ((e1 + 1) % 3 * 3 ^ q0 + (e1 + 1) % 3 * 3 ^ q1)) ∨
         (∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧ i / 3 ^ q1 % 3 = e2 ∧
          j + (e1 * 3 ^ q0 + e1 * 3 ^ q1) =
            i + ((e1 + 2) % 3 * 3 ^ q0 + (e1 + 2) % 3 * 3 ^ q1)))) ∨
      (e1 ≠ e2 ∧ ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧
        i / 3 ^ q1 % 3 = e2 ∧ j + (e1 * 3 ^ q0 + e2 * 3 ^ q1) = i + (e2 * 3 ^ q0 + e1 * 3 ^ q1)))
      j]
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨_, -, _, -, ⟨rfl, ⟨i, hb, hi, rfl, h2, he⟩ | ⟨i, hb, hi, rfl, h2, he⟩⟩ |
          ⟨hab, i, hb, hi, rfl, rfl, he⟩⟩
        · exact ⟨i, hb, hi, Or.inl ⟨h2.symm, Or.inl ((mv i _ _ _ _ j rfl h2 (m3 _)).1 he)⟩⟩
        · exact ⟨i, hb, hi, Or.inl ⟨h2.symm, Or.inr ((mv i _ _ _ _ j rfl h2 (m3 _)).1 he)⟩⟩
        · exact ⟨i, hb, hi, Or.inr ⟨hab, (mv i _ _ _ _ j rfl rfl (digit_lt_three _ _)).1 he⟩⟩
      · rintro ⟨i, hb, hi, ⟨hab, he | he⟩ | ⟨hab, he⟩⟩
        · exact ⟨_, mem_range3.2 (digit_lt_three i q0), _, mem_range3.2 (digit_lt_three i q1),
            Or.inl ⟨hab, Or.inl ⟨i, hb, hi, rfl, rfl,
              hab ▸ (mv i _ _ _ _ j rfl hab.symm (m3 _)).2 he⟩⟩⟩
        · exact ⟨_, mem_range3.2 (digit_lt_three i q0), _, mem_range3.2 (digit_lt_three i q1),
            Or.inl ⟨hab, Or.inr ⟨i, hb, hi, rfl, rfl,
              hab ▸ (mv i _ _ _ _ j rfl hab.symm (m3 _)).2 he⟩⟩⟩
        · exact ⟨_, mem_range3.2 (digit_lt_three i q0), _, mem_range3.2 (digit_lt_three i q1),
            Or.inr ⟨hab, i, hb, hi, rfl, rfl,
              (mv i _ _ _ _ j rfl rfl (digit_lt_three _ _)).2 he⟩⟩
    · intro acc e1 he1
      rw [testBit_foldl _ _ j]
      intro acc' e2 he2
      split_ifs with h
      · subst h
        rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true,
          testBit_shift_sel2 hq0 (mem_range3.1 he1) hq1 (mem_range3.1 he2),
          testBit_shift_sel2 hq0 (mem_range3.1 he1) hq1 (mem_range3.1 he2)]
        simp only [true_and, ne_eq, not_true_eq_false, false_and, or_false, or_assoc]
      · rw [Nat.testBit_or, Bool.or_eq_true,
          testBit_shift_sel2 hq0 (mem_range3.1 he1) hq1 (mem_range3.1 he2)]
        simp only [h, false_and, false_or, ne_eq, not_false_eq_true, true_and]
  have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ D := by
    rintro i j hi (⟨-, rfl | rfl⟩ | ⟨-, rfl⟩) <;>
      exact setDigit_lt (setDigit_lt hi hq0 (m3 _)) hq1 (m3 _)
  refine ⟨⟨?_, hlt, hlen, bits_of_rel (s := ⟨vec, q0 :: q1 :: rest, D⟩) R (fun j h => (hbit j).1 h)
    hlt'⟩, traces_of_rel R .h hbit hlt' fun i hi et => ?_⟩
  · simp only [step, stepH, List.nodup_cons, List.mem_cons, not_or]; exact hnd
  · have ha := digit_lt_three i q0
    have hb := digit_lt_three i q1
    simp only [step, stepH]
    rw [decode_cons, decode_cons]
    by_cases hab : i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3
    · simp only [cpcolor1Step, R, hab, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, ne_eq, not_true_eq_false, false_and, true_and,
        or_and_right, exists_or, exists_eq_left]
      rw [decode_setDigit2 hne (m3 _) (m3 _) hnd.1.2 hnd.2.1,
        decode_setDigit2 hne (m3 _) (m3 _) hnd.1.2 hnd.2.1, e231_ofDigit hb, e312_ofDigit hb]
    · simp only [cpcolor1Step, ofDigit_inj ha hb, R, hab, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, ne_eq, not_false_eq_true, false_and, true_and, false_or,
        exists_eq_left]
      rw [decode_setDigit2 hne hb ha hnd.1.2 hnd.2.1]

/-! ### The `U` step -/

theorem testBit_shiftLeft_iff (x k j : ℕ) :
    (x <<< k).testBit j = true ↔ ∃ i, x.testBit i = true ∧ j + 0 = i + k := by
  rw [Nat.testBit_shiftLeft]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨_, h2, by omega⟩
  · rintro ⟨i, h, e⟩
    have : j - k = i := by omega
    rw [this]; exact ⟨by omega, h⟩

theorem stepU_spec {s : St} (hw : Wf s) :
    Wf (step s .u) ∧ (step s .u).traces = cpcolor1Set .u s.traces := by
  obtain ⟨vec, pi, D⟩ := s
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  simp only at hnd hlt hlen hbits
  have hD0 : D ∉ pi := fun h => by have := hlt D h; omega
  have hD1 : D + 1 ∉ pi := fun h => by have := hlt (D + 1) h; omega
  let R : ℕ → ℕ → Prop := fun i j => ∃ c < 3, j = setDigit (setDigit i D c) (D + 1) c
  have hbit : ∀ j, (step ⟨vec, pi, D⟩ .u).vec.testBit j = true ↔
      ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
    intro j
    simp only [step, stepU]
    rw [testBit_foldl _ (fun c => ∃ i, vec.testBit i = true ∧
      j + 0 = i + (c * 3 ^ D + c * 3 ^ (D + 1))) j]
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      have mv : ∀ i, i < 3 ^ D → ∀ c, c < 3 → (j + 0 = i + (c * 3 ^ D + c * 3 ^ (D + 1)) ↔
          j = setDigit (setDigit i D c) (D + 1) c) := fun i hi c hc =>
        move2 (by omega) (digit_eq_zero_of_lt hi le_rfl) (digit_eq_zero_of_lt hi (by omega)) hc
          (by simp) rfl
      constructor
      · rintro ⟨c, hc, i, hb, he⟩
        exact ⟨i, hb, hbits i hb, c, mem_range3.1 hc, (mv i (hbits i hb) c (mem_range3.1 hc)).1 he⟩
      · rintro ⟨i, hb, hi, c, hc, he⟩
        exact ⟨c, mem_range3.2 hc, i, hb, (mv i hi c hc).2 he⟩
    · intro acc c _
      rw [Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_iff]
  have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ (D + 2) := by
    rintro i j hi ⟨c, hc, rfl⟩
    exact setDigit_lt ((setDigit_lt (hi.trans (pow_lt_pow_succ D)) (Nat.lt_succ_self D) hc).trans
      (pow_lt_pow_succ _)) (by omega) hc
  refine ⟨⟨?_, ?_, ?_, bits_of_rel (s := ⟨vec, pi, D⟩) R (fun j h => (hbit j).1 h) hlt'⟩,
    traces_of_rel R .u hbit hlt' fun i hi et => ?_⟩
  · simp only [step, stepU, List.nodup_cons, List.mem_cons, not_or]
    exact ⟨⟨by omega, hD0⟩, hD1, hnd⟩
  · intro p hp
    simp only [step, stepU, List.mem_cons] at hp ⊢
    rcases hp with rfl | rfl | hp
    · omega
    · omega
    · have := hlt p hp; omega
  · simp only [step, stepU, List.length_cons]; omega
  · have dU : ∀ c, c < 3 → decode (D :: (D + 1) :: pi) (setDigit (setDigit i D c) (D + 1) c) =
        ofDigit c :: ofDigit c :: decode pi i := fun c hc =>
      decode_setDigit2 (by omega) hc hc hD0 hD1 i
    simp only [step, stepU, cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨_, ⟨0, by norm_num, rfl⟩, (dU 0 (by norm_num)).symm⟩
      · exact ⟨_, ⟨1, by norm_num, rfl⟩, (dU 1 (by norm_num)).symm⟩
      · exact ⟨_, ⟨2, by norm_num, rfl⟩, (dU 2 (by norm_num)).symm⟩
    · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
      rw [dU c hc]
      interval_cases c <;> simp [ofDigit]

/-! ### The `K` step -/

/-- The bitset of the `K` step before its dead digit is dropped:
`⋃_{e₁ ≠ e₂} shiftBy (sel2 D vec q0 e₁ q1 e₂) (ksum e₁ e₂ 3^q0) (e₁ 3^q0 + e₂ 3^q1)`. -/
def kvec (D vec q0 q1 : ℕ) : ℕ :=
  [0, 1, 2].foldl (fun acc e1 => [0, 1, 2].foldl (fun acc e2 =>
    if e1 = e2 then acc
    else acc ||| shiftBy (sel2 D vec q0 e1 q1 e2) (ksum e1 e2 * 3 ^ q0)
      (e1 * 3 ^ q0 + e2 * 3 ^ q1)) acc) 0

theorem step_k_eq (vec q0 q1 D : ℕ) (rest : List ℕ) :
    step ⟨vec, q0 :: q1 :: rest, D⟩ .k = dropDigit ⟨kvec D vec q0 q1, q0 :: rest, D⟩ q1 := rfl

theorem stepK_spec {s : St} (hw : Wf s) :
    Wf (step s .k) ∧ (step s .k).traces = cpcolor1Set .k s.traces := by
  obtain ⟨vec, pi, D⟩ := s
  rcases pi with _ | ⟨q0, _ | ⟨q1, rest⟩⟩
  · exact zero_spec (s := ⟨vec, [], D⟩) .k hw fun _ => rfl
  · exact zero_spec (s := ⟨vec, [q0], D⟩) .k hw fun _ => rfl
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  simp only at hnd hlt hlen hbits
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hq0 : q0 < D := hlt q0 (by simp)
  have hq1 : q1 < D := hlt q1 (by simp)
  have hne : q0 ≠ q1 := hnd'.1.1
  let R : ℕ → ℕ → Prop := fun i j => i / 3 ^ q0 % 3 ≠ i / 3 ^ q1 % 3 ∧
    j = setDigit (setDigit i q0 (ksum (i / 3 ^ q0 % 3) (i / 3 ^ q1 % 3))) q1 0
  have mv : ∀ i a b c j, i / 3 ^ q0 % 3 = a → i / 3 ^ q1 % 3 = b → c < 3 →
      (j + (a * 3 ^ q0 + b * 3 ^ q1) = i + c * 3 ^ q0 ↔
        j = setDigit (setDigit i q0 c) q1 0) := fun i a b c j ha hb hc =>
    move2 hne ha hb hc rfl (by simp)
  let s1 : St := ⟨kvec D vec q0 q1, q0 :: rest, D⟩
  have hbit : ∀ j, s1.vec.testBit j = true ↔ ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
    intro j
    simp only [s1, kvec]
    rw [testBit_foldl _ (fun e1 => ∃ e2 ∈ [0, 1, 2], e1 ≠ e2 ∧ ∃ i, vec.testBit i = true ∧
      i < 3 ^ D ∧ i / 3 ^ q0 % 3 = e1 ∧ i / 3 ^ q1 % 3 = e2 ∧
        j + (e1 * 3 ^ q0 + e2 * 3 ^ q1) = i + ksum e1 e2 * 3 ^ q0) j]
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
      constructor
      · rintro ⟨_, -, _, -, hab, i, hb, hi, rfl, rfl, he⟩
        exact ⟨i, hb, hi, hab, (mv i _ _ _ j rfl rfl
          (ksum_lt (digit_lt_three _ _) (digit_lt_three _ _) hab)).1 he⟩
      · rintro ⟨i, hb, hi, hab, he⟩
        exact ⟨_, mem_range3.2 (digit_lt_three i q0), _, mem_range3.2 (digit_lt_three i q1),
          hab, i, hb, hi, rfl, rfl, (mv i _ _ _ j rfl rfl
            (ksum_lt (digit_lt_three _ _) (digit_lt_three _ _) hab)).2 he⟩
    · intro acc e1 he1
      rw [testBit_foldl _ _ j]
      intro acc' e2 he2
      split_ifs with h
      · simp [h]
      · rw [Nat.testBit_or, Bool.or_eq_true,
          testBit_shift_sel2 hq0 (mem_range3.1 he1) hq1 (mem_range3.1 he2)]
        simp only [ne_eq, h, not_false_eq_true, true_and]
  have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ D := by
    rintro i j hi ⟨hab, rfl⟩
    exact setDigit_lt (setDigit_lt hi hq0 (ksum_lt (digit_lt_three _ _) (digit_lt_three _ _) hab))
      hq1 (by norm_num)
  have hbits1 : ∀ j, s1.vec.testBit j = true → j < 3 ^ s1.D ∧ j / 3 ^ q1 % 3 = 0 := by
    intro j hj
    obtain ⟨i, -, hi, hR⟩ := (hbit j).1 hj
    refine ⟨hlt' i j hi hR, ?_⟩
    rw [hR.2, digit_setDigit (by norm_num)]
    simp
  have htr1 : s1.traces = cpcolor1Set .k (⟨vec, q0 :: q1 :: rest, D⟩ : St).traces := by
    refine traces_of_rel R .k hbit hlt' fun i hi et => ?_
    have ha := digit_lt_three i q0
    have hb := digit_lt_three i q1
    simp only [s1]
    rw [decode_cons, decode_cons]
    by_cases hab : i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3
    · simp [cpcolor1Step, R, hab]
    · have hk := ksum_lt ha hb hab
      have hq1n : q1 ∉ q0 :: rest := by simp [Ne.symm hne, hnd'.2.1]
      simp only [cpcolor1Step, ofDigit_inj ha hb, R, hab, ↓reduceIte, List.mem_cons,
        List.not_mem_nil, or_false, ne_eq, not_false_eq_true, true_and, exists_eq_left]
      rw [decode_setDigit (by norm_num) hq1n, decode_cons, decode_setDigit hk hnd'.1.2,
        digit_setDigit hk, ofDigit_add ha hb hab]
      simp
  have hq1n : q1 ∉ s1.pi := by simp [s1, Ne.symm hne, hnd'.2.1]
  obtain ⟨hD', hnd2, hlt2, hlen2, -, htr2, hb2⟩ :=
    dropDigit_spec (s := s1) (q := q1) (List.nodup_cons.2 ⟨fun h => hnd'.1.2 h, hnd'.2.2⟩)
      (fun p hp => hlt p (by simp only [s1, List.mem_cons] at hp ⊢; tauto)) hq1 hq1n hbits1
  rw [step_k_eq]
  refine ⟨⟨hnd2, hlt2, ?_, fun j hj => (hb2 j hj).1⟩, htr2.trans htr1⟩
  rw [hlen2, hD']
  simp only [s1, List.length_cons] at hlen ⊢
  omega

/-! ### The `A` step -/

/-- The bitset of the `A` step on a ring of two positions: `⋃_e sel2 D vec q0 e q1 e`. -/
def avec2 (D vec q0 q1 : ℕ) : ℕ := [0, 1, 2].foldl (fun acc e => acc ||| sel2 D vec q0 e q1 e) 0

/-- The bitset of the `A` step on a longer ring before its two dead digits are dropped:
`⋃_e shiftBy (sel2 D vec q0 e q1 e) 0 (e 3^q0 + e 3^q1)`. -/
def avec (D vec q0 q1 : ℕ) : ℕ :=
  [0, 1, 2].foldl (fun acc e =>
    acc ||| shiftBy (sel2 D vec q0 e q1 e) 0 (e * 3 ^ q0 + e * 3 ^ q1)) 0

theorem step_a_eq2 (vec q0 q1 D : ℕ) :
    step ⟨vec, [q0, q1], D⟩ .a = ⟨avec2 D vec q0 q1, [q0, q1], D⟩ := rfl

theorem step_a_eq (vec q0 q1 r D : ℕ) (rest : List ℕ) :
    step ⟨vec, q0 :: q1 :: r :: rest, D⟩ .a =
      dropDigit (dropDigit ⟨avec D vec q0 q1, r :: rest, D⟩ (max q0 q1)) (min q0 q1) := rfl

theorem stepA_spec {s : St} (hw : Wf s) :
    Wf (step s .a) ∧ (step s .a).traces = cpcolor1Set .a s.traces := by
  obtain ⟨vec, pi, D⟩ := s
  rcases pi with _ | ⟨q0, _ | ⟨q1, rest⟩⟩
  · exact zero_spec (s := ⟨vec, [], D⟩) .a hw fun _ => rfl
  · exact zero_spec (s := ⟨vec, [q0], D⟩) .a hw fun _ => rfl
  obtain ⟨hnd, hlt, hlen, hbits⟩ := hw
  simp only at hnd hlt hlen hbits
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  have hq0 : q0 < D := hlt q0 (by simp)
  have hq1 : q1 < D := hlt q1 (by simp)
  have hne : q0 ≠ q1 := hnd'.1.1
  rcases rest with _ | ⟨r, rest⟩
  · -- a ring of two positions
    let R : ℕ → ℕ → Prop := fun i j => j = i ∧ i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3
    have hbit : ∀ j, (step ⟨vec, [q0, q1], D⟩ .a).vec.testBit j = true ↔
        ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
      intro j
      rw [step_a_eq2, avec2, testBit_foldl _ (fun e => vec.testBit j = true ∧ j < 3 ^ D ∧
        j / 3 ^ q0 % 3 = e ∧ j / 3 ^ q1 % 3 = e) j]
      · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨e, -, hb, hi, h1, h2⟩; exact ⟨j, hb, hi, rfl, h1.trans h2.symm⟩
        · rintro ⟨i, hb, hi, rfl, hab⟩
          exact ⟨_, mem_range3.2 (digit_lt_three j q0), hb, hi, rfl, hab.symm⟩
      · intro acc e he
        rw [Nat.testBit_or, Bool.or_eq_true,
          testBit_sel2 hq0 (mem_range3.1 he) hq1 (mem_range3.1 he)]
    have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ D := by
      rintro i j hi ⟨rfl, -⟩; exact hi
    refine ⟨⟨hnd, hlt, hlen, bits_of_rel (s := ⟨vec, [q0, q1], D⟩) R (fun j h => (hbit j).1 h)
      hlt'⟩, traces_of_rel R .a hbit hlt' fun i hi et => ?_⟩
    have ha := digit_lt_three i q0
    have hb := digit_lt_three i q1
    rw [step_a_eq2]
    simp only [decode_cons]
    by_cases hab : i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3
    · simp [cpcolor1Step, R, hab, decode]
    · simp [cpcolor1Step, ofDigit_inj ha hb, R, hab]
  · -- a longer ring
    have hrn0 : q0 ∉ r :: rest := hnd'.1.2
    have hrn1 : q1 ∉ r :: rest := hnd'.2.1
    let R : ℕ → ℕ → Prop := fun i j => i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3 ∧
      j = setDigit (setDigit i q0 0) q1 0
    have mv : ∀ i a b j, i / 3 ^ q0 % 3 = a → i / 3 ^ q1 % 3 = b →
        (j + (a * 3 ^ q0 + b * 3 ^ q1) = i + 0 ↔ j = setDigit (setDigit i q0 0) q1 0) :=
      fun i a b j ha hb => move2 hne ha hb (by norm_num) rfl (by simp)
    let s1 : St := ⟨avec D vec q0 q1, r :: rest, D⟩
    have hbit : ∀ j, s1.vec.testBit j = true ↔
        ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧ R i j := by
      intro j
      simp only [s1, avec]
      rw [testBit_foldl _ (fun e => ∃ i, vec.testBit i = true ∧ i < 3 ^ D ∧
        i / 3 ^ q0 % 3 = e ∧ i / 3 ^ q1 % 3 = e ∧ j + (e * 3 ^ q0 + e * 3 ^ q1) = i + 0) j]
      · simp only [Nat.zero_testBit, Bool.false_eq_true, false_or]
        constructor
        · rintro ⟨_, -, i, hb, hi, rfl, h2, he⟩
          exact ⟨i, hb, hi, h2.symm, (mv i _ _ j rfl h2).1 he⟩
        · rintro ⟨i, hb, hi, hab, he⟩
          exact ⟨_, mem_range3.2 (digit_lt_three i q0), i, hb, hi, rfl, hab.symm,
            (mv i _ _ j rfl hab.symm).2 he⟩
      · intro acc e he
        rw [Nat.testBit_or, Bool.or_eq_true,
          testBit_shift_sel2 hq0 (mem_range3.1 he) hq1 (mem_range3.1 he)]
    have hlt' : ∀ i j, i < 3 ^ D → R i j → j < 3 ^ D := by
      rintro i j hi ⟨-, rfl⟩
      exact setDigit_lt (setDigit_lt hi hq0 (by norm_num)) hq1 (by norm_num)
    have hbits1 : ∀ j, s1.vec.testBit j = true →
        j < 3 ^ s1.D ∧ j / 3 ^ q0 % 3 = 0 ∧ j / 3 ^ q1 % 3 = 0 := by
      intro j hj
      obtain ⟨i, -, hi, hR⟩ := (hbit j).1 hj
      refine ⟨hlt' i j hi hR, ?_, ?_⟩ <;>
        · rw [hR.2, digit_setDigit (by norm_num), digit_setDigit (by norm_num)]
          simp
    have htr1 : s1.traces = cpcolor1Set .a (⟨vec, q0 :: q1 :: r :: rest, D⟩ : St).traces := by
      refine traces_of_rel R .a hbit hlt' fun i hi et => ?_
      have ha := digit_lt_three i q0
      have hb := digit_lt_three i q1
      have hL : decode (r :: rest) i ≠ [] := by simp [decode]
      simp only [s1]
      rw [decode_cons, decode_cons]
      by_cases hab : i / 3 ^ q0 % 3 = i / 3 ^ q1 % 3
      · simp only [cpcolor1Step, R, hab, hL, ↓reduceIte, List.mem_cons,
          List.not_mem_nil, or_false, true_and, exists_eq_left]
        rw [decode_setDigit (by norm_num) hrn1, decode_setDigit (by norm_num) hrn0]
      · simp [cpcolor1Step, ofDigit_inj ha hb, R, hab]
    have hmax : max q0 q1 < D := max_lt hq0 hq1
    have hmaxn : max q0 q1 ∉ s1.pi := by
      rcases max_choice q0 q1 with h | h <;> rw [h] <;> assumption
    have hb1max : ∀ j, s1.vec.testBit j = true → j < 3 ^ s1.D ∧ j / 3 ^ max q0 q1 % 3 = 0 := by
      intro j hj
      obtain ⟨h1, h2, h3⟩ := hbits1 j hj
      exact ⟨h1, by rcases max_choice q0 q1 with h | h <;> rw [h] <;> assumption⟩
    obtain ⟨hD2, hnd2, hlt2, hlen2, hmem2, htr2, hb2⟩ :=
      dropDigit_spec (s := s1) (q := max q0 q1) hnd'.2.2
        (fun p hp => hlt p (by simp only [s1, List.mem_cons] at hp ⊢; tauto)) hmax hmaxn hb1max
    have hminmax : min q0 q1 < max q0 q1 := min_lt_max.2 hne
    have hmin : min q0 q1 < (dropDigit s1 (max q0 q1)).D := by rw [hD2]; simp only [s1]; omega
    have hminn : min q0 q1 ∉ (dropDigit s1 (max q0 q1)).pi := by
      intro h
      rcases hmem2 _ h with h | h
      · rcases min_choice q0 q1 with h' | h' <;> rw [h'] at h <;> contradiction
      · omega
    have hb2min : ∀ j, (dropDigit s1 (max q0 q1)).vec.testBit j = true →
        j < 3 ^ (dropDigit s1 (max q0 q1)).D ∧ j / 3 ^ min q0 q1 % 3 = 0 := by
      intro j hj
      obtain ⟨h1, i, hbi, hdig⟩ := hb2 j hj
      refine ⟨h1, ?_⟩
      rw [hdig _ (by omega) (by simp only [s1]; omega)]
      obtain ⟨-, h2, h3⟩ := hbits1 i hbi
      rcases min_choice q0 q1 with h | h <;> rw [h] <;> assumption
    obtain ⟨hD3, hnd3, hlt3, hlen3, -, htr3, hb3⟩ :=
      dropDigit_spec (s := dropDigit s1 (max q0 q1)) (q := min q0 q1) hnd2 hlt2 hmin hminn hb2min
    rw [step_a_eq]
    refine ⟨⟨hnd3, hlt3, ?_, fun j hj => (hb3 j hj).1⟩, htr3.trans (htr2.trans htr1)⟩
    rw [hlen3, hlen2, hD3, hD2]
    simp only [s1, List.length_cons] at hlen ⊢
    omega

/-! ### The base map and whole programs -/

theorem init_spec : Wf init ∧ init.traces = baseTraces := by
  refine ⟨⟨by decide, by decide, rfl, fun j hj => ?_⟩, ?_⟩
  · by_contra h
    have : (init.vec).testBit j = false :=
      Nat.testBit_lt_two_pow ((show init.vec < 2 ^ 9 by decide).trans_le
        (Nat.pow_le_pow_right (by norm_num) (by simp only [init] at h; omega)))
    rw [hj] at this
    exact absurd this (by decide)
  · ext et
    simp only [St.traces, baseTraces, Set.mem_ofPred_eq, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, hi, hb, rfl⟩
      simp only [init] at hi hb
      interval_cases i <;> first | (exfalso; revert hb; decide) | decide
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, by decide, by decide, by decide⟩
      · exact ⟨4, by decide, by decide, by decide⟩
      · exact ⟨8, by decide, by decide, by decide⟩

theorem step_spec {s : St} (hw : Wf s) (st : CpStep) :
    Wf (step s st) ∧ (step s st).traces = cpcolor1Set st s.traces := by
  cases st with
  | r n => exact step_rot_spec hw n
  | r' => exact step_rot'_spec hw
  | y => exact stepY_spec hw
  | h => exact stepH_spec hw
  | u => exact stepU_spec hw
  | k => exact stepK_spec hw
  | a => exact stepA_spec hw

theorem foldr_spec (cp : Cprog) :
    Wf (cp.foldr (fun st s => step s st) init) ∧
      (cp.foldr (fun st s => step s st) init).traces = progTraces cp := by
  induction cp with
  | nil => exact init_spec
  | cons st cp ih =>
    rw [List.foldr_cons]
    obtain ⟨h1, h2⟩ := step_spec ih.1 st
    exact ⟨h1, h2.trans (by rw [ih.2]; rfl)⟩

/-- **Trace sets of programs**: the canonical base-3 trace set computed by `ofProg cp` holds
exactly the ring traces of the program `cp`. -/
theorem ofProg_traces (cp : Cprog) : (ofProg cp).traces = progTraces cp :=
  (canon_spec (foldr_spec cp).1).2.2.1.trans (foldr_spec cp).2

theorem ofProg_wf (cp : Cprog) : Wf (ofProg cp) := (canon_spec (foldr_spec cp).1).1

/-- **Canonical form of program trace sets**: ring position `i` is stored in digit `i`, and the
bitset has no bit at or beyond `3 ^ D`. -/
theorem ofProg_canonical (cp : Cprog) :
    (ofProg cp).pi = List.range (ofProg cp).D ∧ (ofProg cp).vec < 2 ^ 3 ^ (ofProg cp).D := by
  refine ⟨(canon_spec (foldr_spec cp).1).2.2.2, Nat.lt_pow_two_of_testBit _ fun i hi => ?_⟩
  by_contra h
  have := (ofProg_wf cp).2.2.2 i (by simpa using h)
  omega


/-! ### Proper traces and the shortened bitset -/

open Color EdgePerm

theorem sumt_rot (n : ℕ) (et : Colseq) : sumt (rot n et) = sumt et := by
  rw [sumt_eq_sum, sumt_eq_sum]; exact (Trace3.rot_perm n et).sum_eq

theorem mem_rot {n : ℕ} {et : Colseq} {c : Color} : c ∈ rot n et ↔ c ∈ et :=
  (Trace3.rot_perm n et).mem_iff

theorem valid_cpcolor1Step {st : CpStep} {et et' : Colseq} (h : sumt et = c0 ∧ c0 ∉ et)
    (hm : et' ∈ cpcolor1Step st et) : sumt et' = c0 ∧ c0 ∉ et' := by
  have hy : ∀ x : Color, x ≠ c0 → e231 x + e312 x = x ∧ e231 x ≠ c0 ∧ e312 x ≠ c0 := by decide
  cases st with
  | r n =>
    simp only [cpcolor1Step, List.mem_singleton] at hm; subst hm
    exact ⟨(sumt_rot n et).trans h.1, fun h' => h.2 (mem_rot.1 h')⟩
  | r' =>
    simp only [cpcolor1Step] at hm
    split_ifs at hm
    · simp at hm
    · simp only [List.mem_singleton] at hm; subst hm
      exact ⟨(sumt_rot _ et).trans h.1, fun h' => h.2 (mem_rot.1 h')⟩
  | u =>
    simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl | rfl <;>
      exact ⟨by simpa [← add_assoc] using h.1, by simpa using h.2⟩
  | y =>
    rcases et with _ | ⟨e1, et⟩
    · simp [cpcolor1Step] at hm
    simp only [List.mem_cons, not_or] at h
    obtain ⟨h1, h2, h3⟩ := hy e1 (Ne.symm h.2.1)
    simp only [cpcolor1Step, List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · refine ⟨?_, ?_⟩
      · simp only [sumt_cons] at h ⊢; rw [← add_assoc, h1]; exact h.1
      · simp only [List.mem_cons, not_or]; exact ⟨fun e => h2 e.symm, fun e => h3 e.symm, h.2.2⟩
    · refine ⟨?_, ?_⟩
      · simp only [sumt_cons] at h ⊢; rw [← add_assoc, add_comm (e312 e1), h1]; exact h.1
      · simp only [List.mem_cons, not_or]; exact ⟨fun e => h3 e.symm, fun e => h2 e.symm, h.2.2⟩
  | h =>
    rcases et with _ | ⟨e1, _ | ⟨e2, et⟩⟩
    · simp [cpcolor1Step] at hm
    · simp [cpcolor1Step] at hm
    simp only [List.mem_cons, not_or] at h
    simp only [cpcolor1Step] at hm
    split_ifs at hm with he
    · subst he
      obtain ⟨-, h2, h3⟩ := hy e1 (Ne.symm h.2.1)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl <;>
        exact ⟨by simpa [← add_assoc] using h.1, by
          simp only [List.mem_cons, not_or]
          first
          | exact ⟨fun e => h2 e.symm, fun e => h2 e.symm, h.2.2.2⟩
          | exact ⟨fun e => h3 e.symm, fun e => h3 e.symm, h.2.2.2⟩⟩
    · simp only [List.mem_singleton] at hm; subst hm
      refine ⟨by simpa [← add_assoc, add_comm e1 e2] using h.1, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨h.2.2.1, h.2.1, h.2.2.2⟩
  | k =>
    rcases et with _ | ⟨e1, _ | ⟨e2, et⟩⟩
    · simp [cpcolor1Step] at hm
    · simp [cpcolor1Step] at hm
    simp only [List.mem_cons, not_or] at h
    simp only [cpcolor1Step] at hm
    split_ifs at hm with he
    · simp at hm
    · simp only [List.mem_singleton] at hm; subst hm
      refine ⟨by simpa [← add_assoc] using h.1, ?_⟩
      simp only [List.mem_cons, not_or]
      exact ⟨fun h' => he ((add_eq_zero_iff_eq e1 e2).1 h'.symm), h.2.2.2⟩
  | a =>
    rcases et with _ | ⟨e1, _ | ⟨e2, et⟩⟩
    · simp [cpcolor1Step] at hm
    · simp [cpcolor1Step] at hm
    simp only [List.mem_cons, not_or] at h
    simp only [cpcolor1Step] at hm
    split_ifs at hm with he het
    · subst he
      simp only [List.mem_singleton] at hm; subst hm
      refine ⟨by simp, ?_⟩
      simp only [List.mem_cons, List.not_mem_nil, not_or, or_false]
      exact ⟨h.2.1, h.2.1⟩
    · subst he
      simp only [List.mem_singleton] at hm; subst hm
      exact ⟨by simpa [← add_assoc] using h.1, h.2.2.2⟩
    · simp at hm

/-- **Program traces are proper**: every ring trace of a construction program sums to `c0`
and avoids `c0`. -/
theorem progTraces_valid (cp : Cprog) : ∀ et ∈ progTraces cp, sumt et = c0 ∧ c0 ∉ et := by
  induction cp with
  | nil =>
    intro et het
    simp only [progTraces, List.foldr_nil, baseTraces, Set.mem_insert_iff,
      Set.mem_singleton_iff] at het
    rcases het with rfl | rfl | rfl <;> decide
  | cons st cp ih =>
    rintro et' ⟨et, het, hm⟩
    exact valid_cpcolor1Step (ih et het) hm


theorem testBit_dropLast {n v t : ℕ} (ht : t < 3 ^ (n - 1)) :
    (Kempe.dropLast n v).testBit t = true ↔ ∃ c < 3, v.testBit (t + c * 3 ^ (n - 1)) = true := by
  unfold Kempe.dropLast
  simp only [Nat.testBit_or, Nat.testBit_and, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight,
    ht, decide_true, Bool.and_true, Bool.or_eq_true]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨0, by norm_num, by simpa using h⟩
    · exact ⟨1, by norm_num, by rw [one_mul, Nat.add_comm]; exact h⟩
    · exact ⟨2, by norm_num, by rw [Nat.add_comm]; exact h⟩
  · rintro ⟨c, hc, h⟩
    interval_cases c
    · exact Or.inl (Or.inl (by simpa using h))
    · exact Or.inl (Or.inr (by rw [one_mul, Nat.add_comm] at h; exact h))
    · exact Or.inr (by rw [Nat.add_comm] at h; exact h)

theorem decode_range_top {n t c : ℕ} (hn : 0 < n) (ht : t < 3 ^ (n - 1)) :
    decode (List.range n) (t + c * 3 ^ (n - 1)) =
      decode (List.range (n - 1)) t ++ [ofDigit ((t + c * 3 ^ (n - 1)) / 3 ^ (n - 1) % 3)] := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at ht ⊢
  rw [List.range_succ]
  unfold decode
  rw [List.map_append, List.map_singleton]
  congr 1
  refine List.map_congr_left fun p hp => ?_
  rw [digit_of_mod_eq (j := t) (by rw [Nat.add_mul_mod_self_right]) (List.mem_range.1 hp)]

/-- **Dropping the last position**: for a canonical base-3 trace set of proper zero-sum traces,
the shortened bitset `Kempe.dropLast n s.vec` represents the same traces, each rebuilt from its
first `n - 1` colours. -/
theorem tracesB_dropLast {n : ℕ} {s : St} (hn : 0 < n) (hpi : s.pi = List.range n)
    (hD : s.D = n) (_hv : s.vec < 2 ^ 3 ^ n)
    (hval : ∀ et ∈ s.traces, sumt et = c0 ∧ c0 ∉ et) :
    tracesB n (Kempe.dropLast n s.vec) = s.traces := by
  have hw : 3 ^ n = 3 * 3 ^ (n - 1) := by rw [← Nat.pow_succ']; congr 1; omega
  have hdig : ∀ t c, t < 3 ^ (n - 1) → c < 3 → (t + c * 3 ^ (n - 1)) / 3 ^ (n - 1) % 3 = c :=
    fun t c ht hc => by
      rw [Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)), Nat.div_eq_of_lt ht]; omega
  have hsum : ∀ (l : Colseq) (c : Color), sumt (l ++ [c]) = c0 → c = sumt l := fun l c h => by
    rw [sumt_append, sumt_cons, sumt_nil, add_zero] at h
    exact ((add_eq_zero_iff_eq _ _).1 h).symm
  simp only [St.traces, hpi, hD] at hval ⊢
  ext et
  simp only [tracesB, decodeB, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨t, ht, hb, hne, rfl⟩
    obtain ⟨c, hc, hbc⟩ := (testBit_dropLast ht).1 hb
    have hi : t + c * 3 ^ (n - 1) < 3 ^ n := by rw [hw]; nlinarith
    have hv := hval _ ⟨_, hi, hbc, rfl⟩
    rw [decode_range_top hn ht, hdig t c ht hc] at hv
    refine ⟨_, hi, hbc, ?_⟩
    rw [decode_range_top hn ht, hdig t c ht hc, ← hsum _ _ hv.1]
  · rintro ⟨i, hi, hb, rfl⟩
    have hv := hval _ ⟨i, hi, hb, rfl⟩
    have hti : i % 3 ^ (n - 1) < 3 ^ (n - 1) := Nat.mod_lt _ (Nat.pow_pos (by norm_num))
    have hc : i / 3 ^ (n - 1) < 3 := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm, ← hw]; exact hi)
    have hi' : i = i % 3 ^ (n - 1) + i / 3 ^ (n - 1) * 3 ^ (n - 1) := (Nat.mod_add_div' _ _).symm
    rw [hi', decode_range_top hn hti, hdig _ _ hti hc] at hv ⊢
    have e := hsum _ _ hv.1
    refine ⟨_, hti, (testBit_dropLast hti).2 ⟨_, hc, hi' ▸ hb⟩, ?_, by rw [← e]⟩
    rw [← e]
    exact fun h => hv.2 (List.mem_append_right _ (List.mem_singleton.2 h.symm))

end Trace3

end MetaMathlibExt.FourColor

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.Realize
public import MathlibExt.Computability.BinaryNatEncoding
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Linarith

/-!
# Polynomially realized binary arithmetic

On the canonical binary encoding of natural numbers (least significant bit first), comparison
and addition are finite-state scans of the interleaved encodings of the two operands
(`ZipPad.zipPad`); doubling, halving and parity are finite-state scans of one encoding; and
multiplication iterates shift-and-add (`PolyFun.iterate`).
-/

@[expose] public section

namespace Cslib.Complexity.PolynomialEncoding.NatArith

open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.StreamScan Computability

theorem bitEncode_nat (n : ℕ) : bitEncode n = encodeNat n := rfl

theorem encodeNat_cons {n : ℕ} (hn : n ≠ 0) :
    encodeNat n = decide (n % 2 = 1) :: encodeNat (n / 2) :=
  TM2Recursive.encodeNat_eq_cons hn

/- The interleaved encodings of two numbers not both zero start with their parities. -/
theorem interleave_encodeNat {a b : ℕ} (h : ¬ (a = 0 ∧ b = 0)) :
    ZipPad.interleave (encodeNat a) (encodeNat b) =
      decide (a % 2 = 1) :: decide (b % 2 = 1) ::
        ZipPad.interleave (encodeNat (a / 2)) (encodeNat (b / 2)) := by
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := fun hb => h ⟨rfl, hb⟩
    rw [encodeNat_cons hb]
    simp [ZipPad.interleave_nil_cons, show encodeNat 0 = [] from rfl]
  · by_cases hb : b = 0
    · subst hb
      rw [encodeNat_cons ha]
      simp [ZipPad.interleave_cons_nil, show encodeNat 0 = [] from rfl]
    · rw [encodeNat_cons ha, encodeNat_cons hb, ZipPad.interleave_cons_cons]

theorem interleave_encodeNat_zero :
    ZipPad.interleave (encodeNat 0) (encodeNat 0) = [] := by
  change ZipPad.interleave [] [] = []
  exact ZipPad.interleave_nil_nil

/-! ### Pairs of numbers as interleaved encodings -/

/- A pair of numbers is sent to its interleaved encodings by the interleaving realizer. -/
theorem zipPad_pair (a b : ℕ) :
    ZipPad.zipPad (bitEncode (a, b)) = ZipPad.interleave (encodeNat a) (encodeNat b) :=
  ZipPad.zipPad_delimit_append _ _

/- A scan of the interleaved encodings realizes a function of pairs of numbers. -/
theorem ofPairScan {β : Type} [BitstringEncoding β] {Q : Type} [Finite Q]
    (step : Q → Bool → Q × List Bool) (finish : Q → List Bool) (q₀ : Q) {g : ℕ × ℕ → β}
    (he : ∀ a b, scan step finish q₀ (ZipPad.interleave (encodeNat a) (encodeNat b)) =
      bitEncode (g (a, b))) : PolyFun g := by
  refine ⟨_, ZipPad.isPolyTime_zipPad.comp (polyScan step finish q₀), fun p => ?_⟩
  obtain ⟨a, b⟩ := p
  change scan step finish q₀ (ZipPad.zipPad (bitEncode (a, b))) = _
  rw [zipPad_pair, he]

/-! ### Comparison -/

/- The comparing scan: the last pair of different bits decides, least significant first. -/
def cmpStep : Option Bool × Ordering → Bool → (Option Bool × Ordering) × List Bool
  | (none, o), x => ((some x, o), [])
  | (some x, o), y => ((none, if x = y then o else if y then .lt else .gt), [])

theorem scan_cmp (fin : Ordering → List Bool) : ∀ (n a b : ℕ) (o : Ordering), a + b ≤ n →
    scan cmpStep (fun q => fin q.2) (none, o) (ZipPad.interleave (encodeNat a) (encodeNat b)) =
      fin (if a < b then .lt else if b < a then .gt else o) := by
  intro n
  induction n with
  | zero =>
    intro a b o h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    simp [interleave_encodeNat_zero, scan]
  | succ n ih =>
    intro a b o h
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      simp [interleave_encodeNat_zero, scan]
    · rw [interleave_encodeNat hab]
      simp only [scan, cmpStep]
      rw [ih (a / 2) (b / 2) _ (by omega)]
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;>
        simp only [decide_eq_decide, decide_eq_true_eq, List.nil_append] <;>
        split_ifs <;> first | rfl | omega

instance : Finite (Option Bool × Ordering) := inferInstance

theorem polyFun_lt : PolyFun (fun p : ℕ × ℕ => decide (p.1 < p.2)) :=
  ofPairScan cmpStep (fun q => [q.2 == .lt]) (none, .eq) fun a b => by
    rw [scan_cmp (fun o => [o == .lt]) (a + b) a b .eq le_rfl]
    change _ = [decide (a < b)]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h]
    · simp
    · simp [h, not_lt.2 h.le]

theorem polyFun_le : PolyFun (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) :=
  ofPairScan cmpStep (fun q => [q.2 != .gt]) (none, .eq) fun a b => by
    rw [scan_cmp (fun o => [o != .gt]) (a + b) a b .eq le_rfl]
    change _ = [decide (a ≤ b)]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.le]
    · simp
    · simp [h, not_lt.2 h.le, not_le.2 h]

theorem polyFun_eq : PolyFun (fun p : ℕ × ℕ => decide (p.1 = p.2)) :=
  ofPairScan cmpStep (fun q => [q.2 == .eq]) (none, .eq) fun a b => by
    rw [scan_cmp (fun o => [o == .eq]) (a + b) a b .eq le_rfl]
    change _ = [decide (a = b)]
    rcases lt_trichotomy a b with h | rfl | h
    · simp [h, h.ne]
    · simp
    · simp [h, not_lt.2 h.le, h.ne']

/-! ### Addition -/

/- The adding scan, least significant bit first, with the carry in the state. -/
def addStep : Option Bool × Bool → Bool → (Option Bool × Bool) × List Bool
  | (none, k), x => ((some x, k), [])
  | (some x, k), y => ((none, (x && y) || (x && k) || (y && k)), [x ^^ y ^^ k])

theorem scan_add : ∀ (n a b : ℕ) (k : Bool), a + b ≤ n →
    scan addStep (fun q => if q.2 then [true] else []) (none, k)
      (ZipPad.interleave (encodeNat a) (encodeNat b)) = encodeNat (a + b + k.toNat) := by
  intro n
  induction n with
  | zero =>
    intro a b k h
    obtain ⟨rfl, rfl⟩ : a = 0 ∧ b = 0 := by omega
    rw [interleave_encodeNat_zero]
    cases k <;> rfl
  | succ n ih =>
    intro a b k h
    by_cases hab : a = 0 ∧ b = 0
    · obtain ⟨rfl, rfl⟩ := hab
      rw [interleave_encodeNat_zero]
      cases k <;> rfl
    · rw [interleave_encodeNat hab]
      simp only [scan, addStep]
      rw [ih (a / 2) (b / 2) _ (by omega)]
      have hne : a + b + k.toNat ≠ 0 := by
        rcases not_and_or.1 hab with h' | h' <;> omega
      rw [encodeNat_cons hne]
      rcases Nat.mod_two_eq_zero_or_one a with h1 | h1 <;>
        rcases Nat.mod_two_eq_zero_or_one b with h2 | h2 <;> cases k <;>
        simp only [h1, h2, zero_ne_one, decide_false, decide_true, bne_self_eq_false,
          Bool.and_self, Bool.or_self, Bool.toNat_false, Bool.toNat_true, add_zero,
          List.cons_append, List.nil_append, List.cons.injEq, false_eq_decide_iff,
          true_eq_decide_iff, Nat.mod_two_not_eq_one, Bool.bne_true, Bool.bne_false,
          Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_true, Bool.or_false] <;>
        exact ⟨by omega, congrArg encodeNat (by omega)⟩

theorem polyFun_add : PolyFun (fun p : ℕ × ℕ => p.1 + p.2) :=
  ofPairScan addStep (fun q => if q.2 then [true] else []) (none, false) fun a b => by
    rw [scan_add (a + b) a b false le_rfl]
    rfl

/-! ### Doubling, halving and parity -/

/- Doubling prepends a zero bit to a nonempty encoding. -/
def dblStep : Bool → Bool → Bool × List Bool
  | false, b => (true, [false, b])
  | true, b => (true, [b])

theorem polyFun_double : PolyFun (fun n : ℕ => 2 * n) := by
  refine PolyFun.ofScan dblStep (fun _ => []) false fun n => ?_
  rw [bitEncode_nat, bitEncode_nat]
  have hcopy : ∀ x : List Bool, scan dblStep (fun _ => []) true x = x := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, dblStep, ih]
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [encodeNat_cons hn, encodeNat_cons (by omega : 2 * n ≠ 0)]
    simp only [scan, dblStep, hcopy]
    have h1 : 2 * n % 2 = 0 := by omega
    have h2 : 2 * n / 2 = n := by omega
    rw [h1, h2, encodeNat_cons hn]
    rfl

/- Halving drops the first bit. -/
def halfStep : Bool → Bool → Bool × List Bool
  | false, _ => (true, [])
  | true, b => (true, [b])

theorem polyFun_half : PolyFun (fun n : ℕ => n / 2) := by
  refine PolyFun.ofScan halfStep (fun _ => []) false fun n => ?_
  rw [bitEncode_nat, bitEncode_nat]
  have hcopy : ∀ x : List Bool, scan halfStep (fun _ => []) true x = x := by
    intro x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, halfStep, ih]
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [encodeNat_cons hn]
    simp only [scan, halfStep, hcopy, List.nil_append]

/- Parity reads the first bit. -/
def oddStep : Option Bool → Bool → Option Bool × List Bool
  | none, b => (some b, [])
  | some c, _ => (some c, [])

theorem polyFun_odd : PolyFun (fun n : ℕ => decide (n % 2 = 1)) := by
  refine PolyFun.ofScan oddStep (fun q => [q.getD false]) none fun n => ?_
  rw [bitEncode_nat]
  have hrest : ∀ (c : Bool) (x : List Bool),
      scan oddStep (fun q => [q.getD false]) (some c) x = [c] := by
    intro c x
    induction x with
    | nil => rfl
    | cons b x ih => simp [scan, oddStep, ih]
  by_cases hn : n = 0
  · subst hn; rfl
  · rw [encodeNat_cons hn]
    simp only [scan, oddStep, hrest]
    rfl

/-! ### Multiplication -/

theorem length_bitEncode_nat (n : ℕ) : (bitEncode n).length = n.size := by
  rw [bitEncode_nat, BinaryNatEncoding.length_encodeNat]

theorem length_bitEncode_pair {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (a : α) (b : β) :
    (bitEncode (a, b)).length = 2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  change (delimit (bitEncode a) ++ bitEncode b).length = _
  rw [List.length_append, BitstringEncoding.length_delimit]

/- One step of shift-and-add multiplication on `(acc, a, b)`. -/
def mulStep (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  if s.2.2 = 0 then s else (if s.2.2 % 2 = 1 then s.1 + s.2.1 else s.1, 2 * s.2.1, s.2.2 / 2)

theorem polyFun_mulStep : PolyFun mulStep := by
  have hb : PolyFun (fun s : ℕ × ℕ × ℕ => s.2.2) := PolyFun.snd.comp PolyFun.snd
  have ha : PolyFun (fun s : ℕ × ℕ × ℕ => s.2.1) := PolyFun.snd.comp PolyFun.fst
  have hacc : PolyFun (fun s : ℕ × ℕ × ℕ => s.1) := PolyFun.fst
  have hz : PolyFun (fun s : ℕ × ℕ × ℕ => decide (s.2.2 = 0)) :=
    (PolyFun.pair hb (PolyFun.const 0)).comp polyFun_eq
  have ho : PolyFun (fun s : ℕ × ℕ × ℕ => decide (s.2.2 % 2 = 1)) := hb.comp polyFun_odd
  have hsum : PolyFun (fun s : ℕ × ℕ × ℕ => s.1 + s.2.1) := (PolyFun.pair hacc ha).comp polyFun_add
  have hnew : PolyFun (fun s : ℕ × ℕ × ℕ =>
      ((if s.2.2 % 2 = 1 then s.1 + s.2.1 else s.1), 2 * s.2.1, s.2.2 / 2)) := by
    refine PolyFun.pair ?_ (PolyFun.pair (ha.comp polyFun_double) (hb.comp polyFun_half))
    exact (PolyFun.ite ho hsum hacc).congr fun s => by simp
  exact (PolyFun.ite hz PolyFun.id' hnew).congr fun s => by simp [mulStep]

theorem mulStep_iterate (a b : ℕ) : ∀ i : ℕ,
    (mulStep^[i] (0, a, b)).1 + (mulStep^[i] (0, a, b)).2.1 * (mulStep^[i] (0, a, b)).2.2 = a * b ∧
      (mulStep^[i] (0, a, b)).2.2 = b / 2 ^ i ∧
      (mulStep^[i] (0, a, b)).2.1 ≤ a * 2 ^ (min i b.size) := by
  intro i
  induction i with
  | zero => simp
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    obtain ⟨h1, h2, h3⟩ := ih
    generalize mulStep^[i] (0, a, b) = s at h1 h2 h3
    obtain ⟨acc, a', b'⟩ := s
    simp only at h1 h2 h3
    unfold mulStep
    dsimp only
    by_cases hb0 : b' = 0
    · simp only [hb0, ite_true]
      subst hb0
      refine ⟨by simpa using h1, ?_, ?_⟩
      · rw [pow_succ, ← Nat.div_div_eq_div_mul, ← h2]
      · refine h3.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) ?_))
        omega
    · simp only [hb0, ite_false]
      refine ⟨?_, ?_, ?_⟩
      · rcases Nat.mod_two_eq_zero_or_one b' with h | h
        · rw [ite_eq_right (by omega)]
          rw [← h1]
          have := Nat.div_add_mod b' 2
          rw [h] at this
          nlinarith
        · rw [ite_eq_left h]
          rw [← h1]
          have := Nat.div_add_mod b' 2
          rw [h] at this
          nlinarith
      · rw [h2, pow_succ, Nat.div_div_eq_div_mul]
      · have hi : i < b.size := by
          by_contra hc
          apply hb0
          rw [h2]
          exact Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_size_self b)
            (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [min_eq_left hi.le, min_eq_left (by omega : i + 1 ≤ b.size)] at *
        rw [pow_succ]
        nlinarith

theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size := by
  rw [Nat.size_le, pow_add]
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · simp only [zero_mul]; exact Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  · exact Nat.mul_lt_mul_of_lt_of_le (Nat.lt_size_self a) (Nat.lt_size_self b).le
      (Nat.pow_pos (by omega))

theorem size_pow_two_le (k : ℕ) : (2 ^ k).size ≤ k + 1 := by rw [Nat.size_pow]

/- **Multiplication is polynomially realized.** -/
theorem polyFun_mul : PolyFun (fun p : ℕ × ℕ => p.1 * p.2) := by
  have hinit : PolyFun (fun p : ℕ × ℕ => ((0 : ℕ), p.1, p.2)) :=
    PolyFun.pair (PolyFun.const 0) (PolyFun.pair PolyFun.fst PolyFun.snd)
  let padF : ℕ × ℕ → Raw := fun p =>
    ⟨bitEncode p ++ bitEncode p ++ bitEncode p ++ bitEncode p ++ bitEncode p ++ [true, true]⟩
  have hpad : PolyFun padF := by
    refine ⟨fun x => x ++ x ++ x ++ x ++ x ++ [true, true], ?_, fun _ => rfl⟩
    have hc : IsPolyTime (fun _ : List Bool => [true, true]) := by
      obtain ⟨r, hr, hre⟩ := PolyFun.const (α := Raw) (⟨[true, true]⟩ : Raw)
      refine (show r = fun _ => [true, true] from funext fun x => ?_) ▸ hr
      exact hre ⟨x⟩
    exact polyAppend (polyAppend (polyAppend (polyAppend (polyAppend PolyFun.isPolyTime_copy
      PolyFun.isPolyTime_copy) PolyFun.isPolyTime_copy) PolyFun.isPolyTime_copy)
      PolyFun.isPolyTime_copy) hc
  have h := PolyFun.ofLoop polyFun_mulStep hinit hpad PolyFun.fst (fun p i _ => by
    obtain ⟨a, b⟩ := p
    obtain ⟨h1, h2, h3⟩ := mulStep_iterate a b i
    generalize mulStep^[i] (0, a, b) = s at h1 h2 h3
    obtain ⟨acc, a', b'⟩ := s
    simp only at h1 h2 h3
    simp only [padF, List.length_append, length_bitEncode_pair, length_bitEncode_nat,
      List.length_cons, List.length_nil]
    have hacc : acc.size ≤ a.size + b.size :=
      (Nat.size_le_size (show acc ≤ a * b by omega)).trans (size_mul_le a b)
    have ha' : a'.size ≤ a.size + b.size + 1 := by
      refine (Nat.size_le_size h3).trans ((size_mul_le _ _).trans ?_)
      have := size_pow_two_le (min i b.size)
      omega
    have hb' : b'.size ≤ b.size := Nat.size_le_size (by rw [h2]; exact Nat.div_le_self _ _)
    omega)
  refine h.congr fun p => ?_
  obtain ⟨a, b⟩ := p
  dsimp only
  generalize hN : 3 * (bitEncode (padF (a, b), ((0 : ℕ), a, b))).length + 1 = N
  have hNb : b.size ≤ N := by
    rw [← hN]
    simp only [length_bitEncode_pair, length_bitEncode_nat]
    omega
  obtain ⟨h1, h2, -⟩ := mulStep_iterate a b N
  have : b / 2 ^ N = 0 :=
    Nat.div_eq_of_lt (lt_of_lt_of_le (Nat.lt_size_self b) (Nat.pow_le_pow_right (by omega) hNb))
  rw [h2, this, mul_zero, add_zero] at h1
  exact h1

end Cslib.Complexity.PolynomialEncoding.NatArith

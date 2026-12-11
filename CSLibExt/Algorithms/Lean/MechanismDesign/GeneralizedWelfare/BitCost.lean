/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare
public import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section

/-!
# Bit-operation cost of the generalized-welfare mechanism

`GeneralizedWelfare` counts comparisons and ring operations at unit cost. This file prices the
same construction from explicit utility and silent-value tables on binary-encoded rationals.
It bounds arithmetic cost in a random-access model with free table access.

## Cost model

Costs are counted in Cslib's `TimeM ℕ`, one tick per single-bit step:

* naturals are little-endian bit lists (`Bits`, leading zeros allowed);
* `addC` is ripple-carry addition, one tick per full-adder step (`addC_time`);
* `mulB` is shift-and-add multiplication, one tick per bit of the first operand plus its
  additions (`mulB_time_le`);
* `leB` compares two bit lists, one tick per bit position (`leB_time`);
* an integer is a pair `pos - neg` of naturals (`BZ`) and a rational is an unreduced pair
  `num / den` (`BQ`); `addQT`, `mulQT`, `leQT` and `ltQT` are built from the three primitives
  above, so their costs are *derived*, not annotated.

`addC_val`, `mulB_val` and `leB_ret` give the natural-number semantics. Rational addition
and comparisons are correct for positive denominators (`addQT_qval`, `leQT_ret`, `ltQT_ret`);
`mulQT_qval` gives the value of a product. The bounds `addC_length`, `mulB_length_le`,
`addQT_len` and `mulQT_len` control result lengths. The weighted-sum accumulator grows at most
linearly in the number of types for fixed entry length (`weightedSumQT_bound`); no gcd is needed.

## Main results

The following statements assume a well-formed binary instance: every denominator is positive.
* `bitMechanismT_ret`: the returned outcomes and payments denote the single-agent construction.
* `bitDecideT_ret`: the answer equals the rational weighted threshold comparison.
  `bitDecideT_eq_true_iff` also assumes nonnegative type weights: the answer is true iff some
  nonmanipulable deterministic mechanism meets that threshold. A probability interpretation
  additionally requires the weights to sum to one.
* `bitDecideT_time_le` bounds the total decision cost by the number of types, outcomes and entry
  lengths. `bitDecideT_time_le_inputBits` gives at most `14000 (S + 1)^5` ticks for the structural
  size `S = I.inputBits`; a bound in the length of a wire code further needs an upper bound on `S`
  in terms of that length.

## Scope

The input supplies the utility and silent-value tables separately. Reconstructing this
decomposition from an objective table is not counted. Random access to a table entry, indexing
and assembling the output from computed entries are free. No Turing-machine simulation is proved.

## References

* V. Conitzer and T. Sandholm, *Automated mechanism design: complexity results stemming from the
  single-agent setting*, ICEC 2003, §6, Theorem 3. The bit-operation analysis is this file’s own.
-/

namespace CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

open Cslib.Algorithms.Lean

/-- A natural number in binary, least significant bit first. Leading zeros are allowed. -/
abbrev Bits := List Bool

/-- The value of a bit list. -/
def val : Bits → ℕ
  | [] => 0
  | b :: bs => b.toNat + 2 * val bs

@[simp] theorem val_nil : val [] = 0 := rfl
@[simp] theorem val_cons (b : Bool) (bs : Bits) : val (b :: bs) = b.toNat + 2 * val bs := rfl

/-- Majority of three bits: the carry of a full adder. -/
def maj (x y c : Bool) : Bool := (x && y) || (x && c) || (y && c)

theorem full_adder (x y c : Bool) :
    x.toNat + y.toNat + c.toNat = (xor (xor x y) c).toNat + 2 * (maj x y c).toNat := by
  cases x <;> cases y <;> cases c <;> rfl

/-- Ripple-carry addition with carry-in `c`; one tick per full-adder step. The result has one
more bit than the longer operand. -/
def addC : Bits → Bits → Bool → TimeM ℕ Bits
  | [], [], c => pure [c]
  | x :: a, [], c => do
    TimeM.tick 1
    let r ← addC a [] (maj x false c)
    pure (xor (xor x false) c :: r)
  | [], y :: b, c => do
    TimeM.tick 1
    let r ← addC [] b (maj false y c)
    pure (xor (xor false y) c :: r)
  | x :: a, y :: b, c => do
    TimeM.tick 1
    let r ← addC a b (maj x y c)
    pure (xor (xor x y) c :: r)

theorem addC_val : ∀ (a b : Bits) (c : Bool), val (addC a b c).ret = val a + val b + c.toNat
  | [], [], c => by simp [addC]
  | x :: a, [], c => by
    have := full_adder x false c
    simp only [addC, TimeM.ret_bind, TimeM.ret_pure, val_cons, addC_val a [] (maj x false c),
      val_nil] at this ⊢
    simp only [Bool.toNat_false] at this
    omega
  | [], y :: b, c => by
    have := full_adder false y c
    simp only [addC, TimeM.ret_bind, TimeM.ret_pure, val_cons, addC_val [] b (maj false y c),
      val_nil] at this ⊢
    simp only [Bool.toNat_false] at this
    omega
  | x :: a, y :: b, c => by
    have := full_adder x y c
    simp only [addC, TimeM.ret_bind, TimeM.ret_pure, val_cons, addC_val a b (maj x y c)] at this ⊢
    omega

theorem addC_length : ∀ (a b : Bits) (c : Bool),
    (addC a b c).ret.length = max a.length b.length + 1
  | [], [], c => by simp [addC]
  | x :: a, [], c => by simp [addC, addC_length a [] (maj x false c)]
  | [], y :: b, c => by simp [addC, addC_length [] b (maj false y c)]
  | x :: a, y :: b, c => by simp [addC, addC_length a b (maj x y c)]

theorem addC_time : ∀ (a b : Bits) (c : Bool), (addC a b c).time = max a.length b.length
  | [], [], c => by simp [addC]
  | x :: a, [], c => by simp [addC, addC_time a [] (maj x false c)]; omega
  | [], y :: b, c => by simp [addC, addC_time [] b (maj false y c)]; omega
  | x :: a, y :: b, c => by simp [addC, addC_time a b (maj x y c)]; omega

/-- Shift-and-add multiplication: for each bit of `a`, from the most significant down, double
the partial product and add `b` when the bit is set. One tick per bit of `a` for the test,
plus the cost of the additions. -/
def mulB : Bits → Bits → TimeM ℕ Bits
  | [], _ => pure []
  | x :: a, b => do
    let r ← mulB a b
    TimeM.tick 1
    if x then addC b (false :: r) false else pure (false :: r)

theorem mulB_val : ∀ (a b : Bits), val (mulB a b).ret = val a * val b
  | [], b => by simp [mulB]
  | x :: a, b => by
    cases x
    · simp [mulB, mulB_val a b]; ring
    · simp [mulB, addC_val, mulB_val a b]; ring

theorem mulB_length_le : ∀ (a b : Bits), (mulB a b).ret.length ≤ 2 * a.length + b.length
  | [], b => by simp [mulB]
  | x :: a, b => by
    have ih := mulB_length_le a b
    cases x
    · simp [mulB]; omega
    · simp [mulB, addC_length]; omega

theorem mulB_time_le : ∀ (a b : Bits),
    (mulB a b).time ≤ a.length * (2 * a.length + b.length + 2)
  | [], b => by simp [mulB]
  | x :: a, b => by
    have ih := mulB_time_le a b
    have hl := mulB_length_le a b
    cases x
    · simp only [mulB, TimeM.time_bind, TimeM.time_tick, Bool.false_eq_true, ↓reduceIte,
        TimeM.time_pure, List.length_cons]
      nlinarith
    · simp only [mulB, TimeM.time_bind, TimeM.time_tick, ↓reduceIte, addC_time,
        List.length_cons]
      have : max b.length ((mulB a b).ret.length + 1) ≤ 2 * a.length + b.length + 1 := by omega
      nlinarith

/-- One step of the comparison scan: equal bits keep the verdict of the lower-order bits;
different bits decide it in favor of the operand with the set bit. -/
def leStep (x y acc : Bool) : Bool := if x = y then acc else y

/-- Compare from the least significant bit up; `acc` is the verdict `≤` for the bits already
seen. One tick per bit position. -/
def leAux : Bits → Bits → Bool → TimeM ℕ Bool
  | [], [], acc => pure acc
  | x :: a, [], acc => do
    TimeM.tick 1
    leAux a [] (leStep x false acc)
  | [], y :: b, acc => do
    TimeM.tick 1
    leAux [] b (leStep false y acc)
  | x :: a, y :: b, acc => do
    TimeM.tick 1
    leAux a b (leStep x y acc)

theorem leStep_spec (x y acc : Bool) (A B : ℕ) :
    (A < B ∨ (A = B ∧ leStep x y acc = true)) ↔
      (x.toNat + 2 * A < y.toNat + 2 * B ∨
        (x.toNat + 2 * A = y.toNat + 2 * B ∧ acc = true)) := by
  cases x <;> cases y <;> cases acc <;> simp [leStep] <;> omega

theorem leAux_spec : ∀ (a b : Bits) (acc : Bool),
    (leAux a b acc).ret = true ↔ (val a < val b ∨ (val a = val b ∧ acc = true))
  | [], [], acc => by simp [leAux]
  | x :: a, [], acc => by
    simp only [leAux, TimeM.ret_bind, leAux_spec a [] (leStep x false acc), val_cons]
    simpa using leStep_spec x false acc (val a) 0
  | [], y :: b, acc => by
    simp only [leAux, TimeM.ret_bind, leAux_spec [] b (leStep false y acc), val_cons]
    simpa using leStep_spec false y acc 0 (val b)
  | x :: a, y :: b, acc => by
    simp only [leAux, TimeM.ret_bind, leAux_spec a b (leStep x y acc), val_cons]
    exact leStep_spec x y acc (val a) (val b)

theorem leAux_time : ∀ (a b : Bits) (acc : Bool), (leAux a b acc).time = max a.length b.length
  | [], [], acc => by simp [leAux]
  | x :: a, [], acc => by simp [leAux, leAux_time a [] (leStep x false acc)]; omega
  | [], y :: b, acc => by simp [leAux, leAux_time [] b (leStep false y acc)]; omega
  | x :: a, y :: b, acc => by simp [leAux, leAux_time a b (leStep x y acc)]; omega

/-- Binary comparison `val a ≤ val b`. -/
def leB (a b : Bits) : TimeM ℕ Bool :=
  leAux a b true

theorem leB_ret (a b : Bits) : (leB a b).ret = decide (val a ≤ val b) := by
  rw [Bool.eq_iff_iff, leB, leAux_spec, decide_eq_true_iff]
  simp only [and_true]
  omega

theorem leB_time (a b : Bits) : (leB a b).time = max a.length b.length :=
  leAux_time a b true

theorem mulB_time_le' (a b : Bits) (L : ℕ) (ha : a.length ≤ L) (hb : b.length ≤ L) :
    (mulB a b).time ≤ L * (3 * L + 2) :=
  (mulB_time_le a b).trans (Nat.mul_le_mul ha (by omega))

/-! ### Binary integers and rationals -/

/-- A binary integer, represented as a difference `pos - neg` of two binary naturals. A
sign-magnitude input is the special case where one component is empty. -/
abbrev BZ := Bits × Bits

/-- The value of a binary integer. -/
def zval (z : BZ) : ℤ := (val z.1 : ℤ) - val z.2

/-- A binary rational `num / den`, unreduced. It denotes a rational when `den` is positive. -/
abbrev BQ := BZ × Bits

/-- The value of a binary rational. -/
def qval (q : BQ) : ℚ := (zval q.1 : ℚ) / (val q.2 : ℚ)

/-- The denominator is positive. -/
def Pos (q : BQ) : Prop := 0 < val q.2

/-- Length of a binary rational: the longest of its three bit lists. -/
def lenQ (q : BQ) : ℕ := max q.1.1.length (max q.1.2.length q.2.length)

theorem len_pos_le (q : BQ) : q.1.1.length ≤ lenQ q := le_max_left _ _
theorem len_neg_le (q : BQ) : q.1.2.length ≤ lenQ q :=
  (le_max_left _ _).trans (le_max_right _ _)
theorem len_den_le (q : BQ) : q.2.length ≤ lenQ q :=
  (le_max_right _ _).trans (le_max_right _ _)

/-- Rational addition without reduction: for operands `x = (a⁺ - a⁻) / b` and
`y = (c⁺ - c⁻) / d` it returns the numerator parts `a⁺ d + b c⁺` and `a⁻ d + b c⁻` and the
denominator `b d`, using five multiplications and two additions. Components of the first operand
are always the first (shorter-growth) multiplicand. The result denotes `qval x + qval y` when both
denominators are positive (`addQT_qval`); otherwise it need not: `1/0 + 1/1` returns a zero
denominator and denotes `0`, not `1`. -/
def addQT (x y : BQ) : TimeM ℕ BQ := do
  let a ← mulB x.1.1 y.2
  let b ← mulB x.2 y.1.1
  let c ← mulB x.1.2 y.2
  let d ← mulB x.2 y.1.2
  let p ← addC a b false
  let q ← addC c d false
  let e ← mulB x.2 y.2
  pure ((p, q), e)

/-- Rational multiplication `(a/b)(c/d) = (a c)/(b d)`: five multiplications and two
additions. -/
def mulQT (x y : BQ) : TimeM ℕ BQ := do
  let a ← mulB x.1.1 y.1.1
  let b ← mulB x.1.2 y.1.2
  let c ← mulB x.1.1 y.1.2
  let d ← mulB x.1.2 y.1.1
  let p ← addC a b false
  let q ← addC c d false
  let e ← mulB x.2 y.2
  pure ((p, q), e)

/-- Rational comparison `a/b ≤ c/d`, for positive denominators, by the cross-multiplied
natural inequality `a⁺ d + c⁻ b ≤ c⁺ b + a⁻ d`: four multiplications, two additions and one
comparison. -/
def leQT (x y : BQ) : TimeM ℕ Bool := do
  let a ← mulB x.1.1 y.2
  let b ← mulB y.1.2 x.2
  let c ← mulB y.1.1 x.2
  let d ← mulB x.1.2 y.2
  let l ← addC a b false
  let r ← addC c d false
  leB l r

/-- With positive denominators, decide `x < y` by negating the test for `y ≤ x`. -/
def ltQT (x y : BQ) : TimeM ℕ Bool := do
  let b ← leQT y x
  pure (!b)

theorem addQT_den (x y : BQ) : val (addQT x y).ret.2 = val x.2 * val y.2 := by
  simp [addQT, mulB_val]

theorem mulQT_den (x y : BQ) : val (mulQT x y).ret.2 = val x.2 * val y.2 := by
  simp [mulQT, mulB_val]

theorem addQT_pos {x y : BQ} (hx : Pos x) (hy : Pos y) : Pos (addQT x y).ret := by
  rw [Pos, addQT_den]; exact Nat.mul_pos hx hy

theorem mulQT_pos {x y : BQ} (hx : Pos x) (hy : Pos y) : Pos (mulQT x y).ret := by
  rw [Pos, mulQT_den]; exact Nat.mul_pos hx hy

theorem addQT_qval {x y : BQ} (hx : Pos x) (hy : Pos y) :
    qval (addQT x y).ret = qval x + qval y := by
  have hx' : (val x.2 : ℚ) ≠ 0 := by exact_mod_cast hx.ne'
  have hy' : (val y.2 : ℚ) ≠ 0 := by exact_mod_cast hy.ne'
  simp only [addQT, TimeM.ret_bind, TimeM.ret_pure, qval, zval, addC_val, mulB_val,
    Bool.toNat_false, add_zero]
  field_simp
  push_cast
  ring

theorem mulQT_qval (x y : BQ) : qval (mulQT x y).ret = qval x * qval y := by
  simp only [mulQT, TimeM.ret_bind, TimeM.ret_pure, qval, zval, addC_val, mulB_val,
    Bool.toNat_false, add_zero]
  rw [div_mul_div_comm]
  push_cast
  ring

theorem leQT_ret {x y : BQ} (hx : Pos x) (hy : Pos y) :
    (leQT x y).ret = decide (qval x ≤ qval y) := by
  simp only [leQT, TimeM.ret_bind, leB_ret, addC_val, mulB_val, Bool.toNat_false, add_zero]
  apply decide_eq_decide.mpr
  have hx' : (0 : ℚ) < val x.2 := by exact_mod_cast hx
  have hy' : (0 : ℚ) < val y.2 := by exact_mod_cast hy
  unfold qval zval
  rw [div_le_div_iff₀ hx' hy']
  push_cast
  constructor
  · intro h
    have := (Nat.cast_le (α := ℚ)).mpr h
    push_cast at this
    linarith
  · intro h
    apply (Nat.cast_le (α := ℚ)).mp
    push_cast
    linarith

theorem ltQT_ret {x y : BQ} (hx : Pos x) (hy : Pos y) :
    (ltQT x y).ret = decide (qval x < qval y) := by
  simp only [ltQT, TimeM.ret_bind, TimeM.ret_pure, leQT_ret hy hx, ← decide_not, not_le]

theorem addQT_len (x y : BQ) : lenQ (addQT x y).ret ≤ 2 * lenQ x + lenQ y + 1 := by
  have h1 := mulB_length_le x.1.1 y.2
  have h2 := mulB_length_le x.2 y.1.1
  have h3 := mulB_length_le x.1.2 y.2
  have h4 := mulB_length_le x.2 y.1.2
  have h5 := mulB_length_le x.2 y.2
  have := len_pos_le x; have := len_neg_le x; have := len_den_le x
  have := len_pos_le y; have := len_neg_le y; have := len_den_le y
  simp only [addQT, TimeM.ret_bind, TimeM.ret_pure, lenQ, addC_length]
  omega

theorem mulQT_len (x y : BQ) : lenQ (mulQT x y).ret ≤ 2 * lenQ x + lenQ y + 1 := by
  have h1 := mulB_length_le x.1.1 y.1.1
  have h2 := mulB_length_le x.1.2 y.1.2
  have h3 := mulB_length_le x.1.1 y.1.2
  have h4 := mulB_length_le x.1.2 y.1.1
  have h5 := mulB_length_le x.2 y.2
  have := len_pos_le x; have := len_neg_le x; have := len_den_le x
  have := len_pos_le y; have := len_neg_le y; have := len_den_le y
  simp only [mulQT, TimeM.ret_bind, TimeM.ret_pure, lenQ, addC_length]
  omega

/-- Uniform per-operation bound for rationals whose bit lists have length at most `L`. -/
def opBound (L : ℕ) : ℕ := 17 * (L + 1) ^ 2

theorem opBound_mono {L L' : ℕ} (h : L ≤ L') : opBound L ≤ opBound L' := by
  unfold opBound; gcongr

theorem addQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (addQT x y).time ≤ opBound L := by
  have := len_pos_le x; have := len_neg_le x; have := len_den_le x
  have := len_pos_le y; have := len_neg_le y; have := len_den_le y
  have t1 := mulB_time_le' x.1.1 y.2 L (by omega) (by omega)
  have t2 := mulB_time_le' x.2 y.1.1 L (by omega) (by omega)
  have t3 := mulB_time_le' x.1.2 y.2 L (by omega) (by omega)
  have t4 := mulB_time_le' x.2 y.1.2 L (by omega) (by omega)
  have t5 := mulB_time_le' x.2 y.2 L (by omega) (by omega)
  have h1 := mulB_length_le x.1.1 y.2
  have h2 := mulB_length_le x.2 y.1.1
  have h3 := mulB_length_le x.1.2 y.2
  have h4 := mulB_length_le x.2 y.1.2
  simp only [addQT, TimeM.time_bind, TimeM.time_pure, addC_time, opBound]
  have : max (mulB x.1.1 y.2).ret.length (mulB x.2 y.1.1).ret.length ≤ 3 * L := by omega
  have : max (mulB x.1.2 y.2).ret.length (mulB x.2 y.1.2).ret.length ≤ 3 * L := by omega
  nlinarith

theorem mulQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (mulQT x y).time ≤ opBound L := by
  have := len_pos_le x; have := len_neg_le x; have := len_den_le x
  have := len_pos_le y; have := len_neg_le y; have := len_den_le y
  have t1 := mulB_time_le' x.1.1 y.1.1 L (by omega) (by omega)
  have t2 := mulB_time_le' x.1.2 y.1.2 L (by omega) (by omega)
  have t3 := mulB_time_le' x.1.1 y.1.2 L (by omega) (by omega)
  have t4 := mulB_time_le' x.1.2 y.1.1 L (by omega) (by omega)
  have t5 := mulB_time_le' x.2 y.2 L (by omega) (by omega)
  have h1 := mulB_length_le x.1.1 y.1.1
  have h2 := mulB_length_le x.1.2 y.1.2
  have h3 := mulB_length_le x.1.1 y.1.2
  have h4 := mulB_length_le x.1.2 y.1.1
  simp only [mulQT, TimeM.time_bind, TimeM.time_pure, addC_time, opBound]
  have : max (mulB x.1.1 y.1.1).ret.length (mulB x.1.2 y.1.2).ret.length ≤ 3 * L := by omega
  have : max (mulB x.1.1 y.1.2).ret.length (mulB x.1.2 y.1.1).ret.length ≤ 3 * L := by omega
  nlinarith

theorem leQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (leQT x y).time ≤ opBound L := by
  have := len_pos_le x; have := len_neg_le x; have := len_den_le x
  have := len_pos_le y; have := len_neg_le y; have := len_den_le y
  have t1 := mulB_time_le' x.1.1 y.2 L (by omega) (by omega)
  have t2 := mulB_time_le' y.1.2 x.2 L (by omega) (by omega)
  have t3 := mulB_time_le' y.1.1 x.2 L (by omega) (by omega)
  have t4 := mulB_time_le' x.1.2 y.2 L (by omega) (by omega)
  have h1 := mulB_length_le x.1.1 y.2
  have h2 := mulB_length_le y.1.2 x.2
  have h3 := mulB_length_le y.1.1 x.2
  have h4 := mulB_length_le x.1.2 y.2
  simp only [leQT, TimeM.time_bind, addC_time, leB_time, addC_length, opBound]
  have : max (mulB x.1.1 y.2).ret.length (mulB y.1.2 x.2).ret.length ≤ 3 * L := by omega
  have : max (mulB y.1.1 x.2).ret.length (mulB x.1.2 y.2).ret.length ≤ 3 * L := by omega
  have : max (max (mulB x.1.1 y.2).ret.length (mulB y.1.2 x.2).ret.length + 1)
      (max (mulB y.1.1 x.2).ret.length (mulB x.1.2 y.2).ret.length + 1) ≤ 3 * L + 1 := by
    omega
  nlinarith

theorem ltQT_time_le (x y : BQ) (L : ℕ) (hx : lenQ x ≤ L) (hy : lenQ y ≤ L) :
    (ltQT x y).time ≤ opBound L := by
  simpa [ltQT] using leQT_time_le y x L hy hx

/-! ### The costed scan -/

/-- The rowwise scan of `firstArgmax`, with a counted comparison. -/
def firstArgmaxByT {β : Type} (lt : β → β → TimeM ℕ Bool) :
    {m : ℕ} → (Fin (m + 1) → β) → TimeM ℕ (Fin (m + 1))
  | 0, _ => pure 0
  | m + 1, f => do
    let r ← firstArgmaxByT lt fun j : Fin (m + 1) => f j.castSucc
    let b ← lt (f r.castSucc) (f (Fin.last (m + 1)))
    pure (if b then Fin.last (m + 1) else r.castSucc)

/-- If the counted comparison decides `<` on the keys of all elements satisfying `P`, and every
entry of the row satisfies `P`, the costed scan returns the same outcome as `firstArgmax` on the
keys (same tie rule). A comparator that is correct on `P` can be wrong on an entry outside `P`,
so the hypothesis on every entry is needed. -/
theorem firstArgmaxByT_ret {β γ : Type} [LinearOrder γ] (key : β → γ) (P : β → Prop)
    (lt : β → β → TimeM ℕ Bool) (hlt : ∀ x y, P x → P y → (lt x y).ret = decide (key x < key y)) :
    ∀ {m : ℕ} (f : Fin (m + 1) → β), (∀ j, P (f j)) →
      (firstArgmaxByT lt f).ret = firstArgmax (fun j => key (f j))
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    have ih := firstArgmaxByT_ret key P lt hlt (fun j : Fin (m + 1) => f j.castSucc)
      (fun j => hf _)
    simp only [firstArgmaxByT, TimeM.ret_bind, TimeM.ret_pure, ih, firstArgmax,
      hlt _ _ (hf _) (hf _), decide_eq_true_eq]

theorem firstArgmaxByT_time_le {β : Type} (P : β → Prop) (lt : β → β → TimeM ℕ Bool) (C : ℕ)
    (hlt : ∀ x y, P x → P y → (lt x y).time ≤ C) :
    ∀ {m : ℕ} (f : Fin (m + 1) → β), (∀ j, P (f j)) → (firstArgmaxByT lt f).time ≤ m * C
  | 0, _, _ => by simp [firstArgmaxByT]
  | m + 1, f, hf => by
    have ih := firstArgmaxByT_time_le P lt C hlt (fun j : Fin (m + 1) => f j.castSucc)
      (fun j => hf _)
    have := hlt (f (firstArgmaxByT lt fun j : Fin (m + 1) => f j.castSucc).ret.castSucc)
      (f (Fin.last (m + 1))) (hf _) (hf _)
    simp only [firstArgmaxByT, TimeM.time_bind, TimeM.time_pure]
    nlinarith

/-! ### Weighted sums of binary rationals -/

/-- The binary rational `0 / 1`. -/
def zeroQ : BQ := (([], []), [true])

/-- Counted weighted sum of binary rationals, accumulating from the last index with `mulQT` and
`addQT`; the new term is always the first operand of the addition. When every weight and every
value has a positive denominator, the result has a positive denominator and denotes
`∑ i, qval (p i) * qval (w i)` (`weightedSumQT_spec`); with a zero denominator it need not, since
`addQT` need not. -/
def weightedSumQT : {k : ℕ} → (Fin k → BQ) → (Fin k → BQ) → TimeM ℕ BQ
  | 0, _, _ => pure zeroQ
  | _ + 1, p, w => do
    let s ← weightedSumQT (fun i => p i.succ) (fun i => w i.succ)
    let t ← mulQT (p 0) (w 0)
    addQT t s

theorem weightedSumQT_spec : ∀ {k : ℕ} (p w : Fin k → BQ), (∀ i, Pos (p i)) → (∀ i, Pos (w i)) →
    Pos (weightedSumQT p w).ret ∧
      qval (weightedSumQT p w).ret = ∑ i, qval (p i) * qval (w i)
  | 0, _, _, _, _ => by simp [weightedSumQT, zeroQ, Pos, qval, zval]
  | k + 1, p, w, hp, hw => by
    obtain ⟨h1, h2⟩ := weightedSumQT_spec (fun i => p i.succ) (fun i => w i.succ)
      (fun i => hp _) (fun i => hw _)
    have ht := mulQT_pos (hp 0) (hw 0)
    simp only [weightedSumQT, TimeM.ret_bind]
    refine ⟨addQT_pos ht h1, ?_⟩
    rw [addQT_qval ht h1, mulQT_qval, h2, Fin.sum_univ_succ]

theorem weightedSumQT_bound : ∀ {k : ℕ} (p w : Fin k → BQ) (A : ℕ),
    (∀ i, lenQ (p i) ≤ A) → (∀ i, lenQ (w i) ≤ A) →
      lenQ (weightedSumQT p w).ret ≤ 1 + k * (6 * A + 3) ∧
        (weightedSumQT p w).time ≤ k * (opBound A + opBound (1 + k * (6 * A + 3)))
  | 0, _, _, _, _, _ => by simp [weightedSumQT, zeroQ, lenQ]
  | k + 1, p, w, A, hp, hw => by
    obtain ⟨l1, t1⟩ := weightedSumQT_bound (fun i => p i.succ) (fun i => w i.succ) A
      (fun i => hp _) (fun i => hw _)
    simp only [weightedSumQT, TimeM.time_bind, TimeM.ret_bind]
    set s := (weightedSumQT (fun i => p i.succ) (fun i => w i.succ)).ret
    have lt := mulQT_len (p 0) (w 0)
    have tt := mulQT_time_le (p 0) (w 0) A (hp 0) (hw 0)
    have hD : 1 + (k + 1) * (6 * A + 3) = 1 + k * (6 * A + 3) + (6 * A + 3) := by ring
    have la := addQT_len (mulQT (p 0) (w 0)).ret s
    have ta := addQT_time_le (mulQT (p 0) (w 0)).ret s (1 + (k + 1) * (6 * A + 3))
      (by have := hp 0; have := hw 0; omega) (by omega)
    have hm := opBound_mono (show 1 + k * (6 * A + 3) ≤ 1 + (k + 1) * (6 * A + 3) by omega)
    refine ⟨by have := hp 0; have := hw 0; omega, ?_⟩
    nlinarith

/-! ### Binary instances and the bit-level decision procedure -/

/-- An explicit single-agent instance with binary rational entries. -/
structure BInstance (n m : ℕ) where
  /-- Agent utility table. -/
  u : Fin n → Fin (m + 1) → BQ
  /-- Silent-agent table. -/
  v : Fin (m + 1) → BQ
  /-- Prior weights. -/
  prior : Fin n → BQ
  /-- Threshold. -/
  threshold : BQ

variable {n m : ℕ}

/-- Every entry has a positive denominator. -/
def BInstance.WellFormed (I : BInstance n m) : Prop :=
  (∀ θ o, Pos (I.u θ o)) ∧ (∀ o, Pos (I.v o)) ∧ (∀ θ, Pos (I.prior θ)) ∧ Pos I.threshold

/-- Every entry has bit lists of length at most `B`. -/
def BInstance.LenLe (I : BInstance n m) (B : ℕ) : Prop :=
  (∀ θ o, lenQ (I.u θ o) ≤ B) ∧ (∀ o, lenQ (I.v o) ≤ B) ∧ (∀ θ, lenQ (I.prior θ) ≤ B) ∧
    lenQ I.threshold ≤ B

/-- The rational instance denoted by a binary instance. -/
def BInstance.toInstance (I : BInstance n m) : Instance ℚ n m :=
  ⟨fun θ o => qval (I.u θ o), fun o => qval (I.v o), fun θ => qval (I.prior θ),
    qval I.threshold⟩

/-- One type at the bit level: form the objective row, scan it, record the chosen outcome,
the payment entry and the chosen objective value. -/
def bitRowT (I : BInstance n m) (θ : Fin n) : TimeM ℕ (Fin (m + 1) × BQ × BQ) := do
  let g ← tabulateT fun o => addQT (I.u θ o) (I.v o)
  let o ← firstArgmaxByT ltQT g
  pure (o, I.v o, g o)

/-- All types at the bit level. -/
def bitRowsT (I : BInstance n m) : TimeM ℕ (Fin n → Fin (m + 1) × BQ × BQ) :=
  tabulateT (bitRowT I)

/-- The bit-level construction of the mechanism. On every binary instance it computes, for each
type `θ`, the raw sums `addQT (u θ o) (v o)` over all outcomes, scans them with
`firstArgmaxByT ltQT` using raw cross-multiplied comparisons, and returns the
outcome found together with the raw entry `v o` at that outcome as the payment to the agent. When
every denominator is positive, the outcome is the least maximizer of the rational objective and
the payment entry denotes the payment of the rational construction (`bitMechanismT_ret`). -/
def bitMechanismT (I : BInstance n m) : TimeM ℕ (Fin n → Fin (m + 1) × BQ) := do
  let r ← bitRowsT I
  pure fun θ => ((r θ).1, (r θ).2.1)

/-- The bit-level decision procedure. On every binary instance it computes the rows as in
`bitMechanismT`, the raw weighted sum of the prior entries times the chosen row sums with
`weightedSumQT`, and the raw cross-multiplied comparison `leQT` of the threshold with that sum.
When every denominator is positive, the answer is the rational comparison
`threshold ≤ ∑ θ, prior θ * (u θ (o θ) + v (o θ))` at the chosen outcomes (`bitDecideT_ret`); this
needs no sign condition and no normalization of the weights. With nonnegative weights it also
answers the economic question whether some nonmanipulable deterministic mechanism reaches the
threshold (`bitDecideT_eq_true_iff`); weights summing to one make that score an expectation. -/
def bitDecideT (I : BInstance n m) : TimeM ℕ Bool := do
  let r ← bitRowsT I
  let e ← weightedSumQT I.prior (fun θ => (r θ).2.2)
  leQT I.threshold e

theorem bitRowsT_ret (I : BInstance n m) (hI : I.WellFormed) (θ : Fin n) :
    ((bitRowsT I).ret θ).1 = chosen I.toInstance θ ∧
      ((bitRowsT I).ret θ).2.1 = I.v (chosen I.toInstance θ) ∧
      qval ((bitRowsT I).ret θ).2.2 = objective I.toInstance θ (chosen I.toInstance θ) ∧
      Pos ((bitRowsT I).ret θ).2.2 := by
  obtain ⟨hu, hv, -, -⟩ := hI
  have hg : (fun o => qval (addQT (I.u θ o) (I.v o)).ret) = objective I.toInstance θ := by
    funext o; rw [addQT_qval (hu θ o) (hv o)]; rfl
  have ho : (firstArgmaxByT ltQT (fun o => (addQT (I.u θ o) (I.v o)).ret)).ret =
      chosen I.toInstance θ := by
    rw [firstArgmaxByT_ret qval Pos ltQT (fun x y hx hy => ltQT_ret hx hy) _
      (fun o => addQT_pos (hu θ o) (hv o)), hg]
    rfl
  simp only [bitRowsT, bitRowT, tabulateT_ret, TimeM.ret_bind, TimeM.ret_pure]
  refine ⟨ho, by rw [ho], ?_, ?_⟩
  · rw [ho, ← hg]
  · exact addQT_pos (hu θ _) (hv _)

/-- On a well-formed binary instance (every denominator positive), the construction returns the
same outcome and denotes the same payment to the agent at each type as the rational mechanism. -/
theorem bitMechanismT_ret (I : BInstance n m) (hI : I.WellFormed) (θ : Fin n) :
    ((bitMechanismT I).ret θ).1 = (mechanism I.toInstance).outcome θ ∧
      qval ((bitMechanismT I).ret θ).2 = (mechanism I.toInstance).pay θ := by
  obtain ⟨h1, h2, -, -⟩ := bitRowsT_ret I hI θ
  simp only [bitMechanismT, TimeM.ret_bind, TimeM.ret_pure]
  exact ⟨h1, by rw [h2]; rfl⟩

/-- For any well-formed binary instance, the returned Boolean equals `samdDecide` on the
denoted rationals: it compares the threshold with the weighted score of the row maximizers. -/
theorem bitDecideT_ret (I : BInstance n m) (hI : I.WellFormed) :
    (bitDecideT I).ret = samdDecide I.toInstance := by
  have hr := bitRowsT_ret I hI
  obtain ⟨-, -, hp, ht⟩ := hI
  obtain ⟨he, hq⟩ := weightedSumQT_spec I.prior (fun θ => ((bitRowsT I).ret θ).2.2) hp
    (fun θ => (hr θ).2.2.2)
  simp only [bitDecideT, TimeM.ret_bind]
  rw [leQT_ret ht he, hq, samdDecide]
  apply decide_eq_decide.mpr
  simp only [expectedValue, (hr _).2.2.1]
  rfl

/-- On a well-formed binary instance (every denominator positive) with nonnegative type weights,
the answer is `true` iff a nonmanipulable deterministic mechanism meets the weighted threshold. -/
theorem bitDecideT_eq_true_iff (I : BInstance n m) (hI : I.WellFormed)
    (hp : ∀ θ, 0 ≤ qval (I.prior θ)) : (bitDecideT I).ret = true ↔ SAMDYes I.toInstance := by
  rw [bitDecideT_ret I hI]
  exact samdDecide_eq_true_iff _ hp

theorem bitRowT_time_le (I : BInstance n m) (hI : I.WellFormed) (B : ℕ) (hB : I.LenLe B)
    (θ : Fin n) : (bitRowT I θ).time ≤ (m + 1) * opBound B + m * opBound (3 * B + 1) := by
  obtain ⟨hu, hv, -, -⟩ := hI
  obtain ⟨lu, lv, -, -⟩ := hB
  have h1 : (tabulateT fun o => addQT (I.u θ o) (I.v o)).time ≤ (m + 1) * opBound B := by
    rw [tabulateT_time]
    calc ∑ o, (addQT (I.u θ o) (I.v o)).time ≤ ∑ _o : Fin (m + 1), opBound B :=
          Finset.sum_le_sum fun o _ => addQT_time_le _ _ B (lu θ o) (lv o)
      _ = (m + 1) * opBound B := by simp
  have h2 := firstArgmaxByT_time_le (fun x => lenQ x ≤ 3 * B + 1) ltQT (opBound (3 * B + 1))
    (fun x y hx hy => ltQT_time_le x y _ hx hy) (fun o => (addQT (I.u θ o) (I.v o)).ret)
    (fun o => by have := addQT_len (I.u θ o) (I.v o); have := lu θ o; have := lv o; omega)
  simp only [bitRowT, TimeM.time_bind, TimeM.time_pure, tabulateT_ret]
  omega

/-- **Bit-operation cost, explicit form.** On a well-formed binary instance with `n` types,
`m + 1` outcomes and every bit list of every entry of length at most `B`, the bit-level decision
procedure takes at most
`n * ((m + 1) * opBound B + m * opBound A) + n * (opBound A + opBound (1 + n * (6 * A + 3)))`
`+ opBound (1 + (n + 1) * (6 * A + 3))` ticks, where `A = 3 * B + 1` and `opBound L` bounds the
cost of one rational operation on operands of length at most `L`. The three summands are upper
bounds for the row phase, the weighted sum and the final comparison, not their exact costs. -/
theorem bitDecideT_time_le (I : BInstance n m) (hI : I.WellFormed) (B : ℕ) (hB : I.LenLe B) :
    (bitDecideT I).time ≤
      n * ((m + 1) * opBound B + m * opBound (3 * B + 1)) +
        n * (opBound (3 * B + 1) + opBound (1 + n * (6 * (3 * B + 1) + 3))) +
          opBound (1 + (n + 1) * (6 * (3 * B + 1) + 3)) := by
  have hr := bitRowsT_ret I hI
  have hrows : (bitRowsT I).time ≤ n * ((m + 1) * opBound B + m * opBound (3 * B + 1)) := by
    rw [bitRowsT, tabulateT_time]
    calc ∑ θ, (bitRowT I θ).time ≤ ∑ _θ : Fin n, ((m + 1) * opBound B + m * opBound (3 * B + 1)) :=
          Finset.sum_le_sum fun θ _ => bitRowT_time_le I hI B hB θ
      _ = _ := by simp
  obtain ⟨lu, lv, lp, lt⟩ := hB
  -- Each chosen row sum has length at most `A = 3 * B + 1` (`addQT_len`), so the accumulator of
  -- the weighted sum has length at most `1 + (n + 1) * (6 * A + 3)`.
  have hw : ∀ θ, lenQ ((bitRowsT I).ret θ).2.2 ≤ 3 * B + 1 := by
    intro θ
    simp only [bitRowsT, bitRowT, tabulateT_ret, TimeM.ret_bind, TimeM.ret_pure]
    have := addQT_len (I.u θ (firstArgmaxByT ltQT fun o => (addQT (I.u θ o) (I.v o)).ret).ret)
      (I.v (firstArgmaxByT ltQT fun o => (addQT (I.u θ o) (I.v o)).ret).ret)
    have := lu θ (firstArgmaxByT ltQT fun o => (addQT (I.u θ o) (I.v o)).ret).ret
    have := lv (firstArgmaxByT ltQT fun o => (addQT (I.u θ o) (I.v o)).ret).ret
    omega
  obtain ⟨ls, ts⟩ := weightedSumQT_bound I.prior (fun θ => ((bitRowsT I).ret θ).2.2)
    (3 * B + 1) (fun θ => (lp θ).trans (by omega)) hw
  have hl := leQT_time_le I.threshold
    (weightedSumQT I.prior (fun θ => ((bitRowsT I).ret θ).2.2)).ret
    (1 + (n + 1) * (6 * (3 * B + 1) + 3)) (by nlinarith) (by nlinarith)
  simp only [bitDecideT, TimeM.time_bind]
  omega

/-- On a well-formed instance with entry bit lists of length at most `B`, constructing the
mechanism takes at most `n * ((m + 1) * opBound B + m * opBound (3 * B + 1))` ticks. -/
theorem bitMechanismT_time_le (I : BInstance n m) (hI : I.WellFormed) (B : ℕ) (hB : I.LenLe B) :
    (bitMechanismT I).time ≤ n * ((m + 1) * opBound B + m * opBound (3 * B + 1)) := by
  simp only [bitMechanismT, TimeM.time_bind, TimeM.time_pure, add_zero, bitRowsT, tabulateT_time]
  calc ∑ θ, (bitRowT I θ).time ≤ ∑ _θ : Fin n, ((m + 1) * opBound B + m * opBound (3 * B + 1)) :=
        Finset.sum_le_sum fun θ _ => bitRowT_time_le I hI B hB θ
    _ = _ := by simp

/-! ### Cost in terms of the input length -/

/-- Structural size of a binary rational: the lengths of its three bit lists plus one. This is a
size parameter, not the length of a wire code. For example, `zeroQ` has structural size `2`. -/
def bitsQ (q : BQ) : ℕ := q.1.1.length + q.1.2.length + q.2.length + 1

/-- Structural size of a binary instance: the sum of `bitsQ` over all its entries. It is a size
parameter, not the length of a wire code. -/
def BInstance.inputBits (I : BInstance n m) : ℕ :=
  (∑ θ, ∑ o, bitsQ (I.u θ o)) + (∑ o, bitsQ (I.v o)) + (∑ θ, bitsQ (I.prior θ)) +
    bitsQ I.threshold

theorem lenQ_le_bitsQ (q : BQ) : lenQ q ≤ bitsQ q := by
  have := len_pos_le q; have := len_neg_le q; have := len_den_le q
  unfold bitsQ lenQ; omega

theorem BInstance.lenLe_inputBits (I : BInstance n m) : I.LenLe I.inputBits := by
  refine ⟨fun θ o => ?_, fun o => ?_, fun θ => ?_, ?_⟩
  · have h1 : bitsQ (I.u θ o) ≤ ∑ o', bitsQ (I.u θ o') :=
      Finset.single_le_sum (f := fun o' => bitsQ (I.u θ o')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ o)
    have h2 : ∑ o', bitsQ (I.u θ o') ≤ ∑ θ', ∑ o', bitsQ (I.u θ' o') :=
      Finset.single_le_sum (f := fun θ' => ∑ o', bitsQ (I.u θ' o'))
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ θ)
    have := lenQ_le_bitsQ (I.u θ o)
    unfold BInstance.inputBits; omega
  · have h1 : bitsQ (I.v o) ≤ ∑ o', bitsQ (I.v o') :=
      Finset.single_le_sum (f := fun o' => bitsQ (I.v o')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ o)
    have := lenQ_le_bitsQ (I.v o)
    unfold BInstance.inputBits; omega
  · have h1 : bitsQ (I.prior θ) ≤ ∑ θ', bitsQ (I.prior θ') :=
      Finset.single_le_sum (f := fun θ' => bitsQ (I.prior θ')) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ θ)
    have := lenQ_le_bitsQ (I.prior θ)
    unfold BInstance.inputBits; omega
  · have := lenQ_le_bitsQ I.threshold
    unfold BInstance.inputBits; omega

theorem BInstance.card_le_inputBits (I : BInstance n m) : n + 1 ≤ I.inputBits ∧
    m + 1 ≤ I.inputBits := by
  have hn : n ≤ ∑ θ, bitsQ (I.prior θ) := by
    calc n = ∑ _θ : Fin n, 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun θ _ => by unfold bitsQ; omega
  have hm : m + 1 ≤ ∑ o, bitsQ (I.v o) := by
    calc m + 1 = ∑ _o : Fin (m + 1), 1 := by simp
      _ ≤ _ := Finset.sum_le_sum fun o _ => by unfold bitsQ; omega
  have : 1 ≤ bitsQ I.threshold := by unfold bitsQ; omega
  unfold BInstance.inputBits; omega

/-- **Bit-operation cost, polynomial form.** On a well-formed binary instance of structural size
`S = I.inputBits`, the bit-level decision procedure takes at most `14000 (S + 1)^5` ticks. This is
a bound in `S`. A bound in the length `ℓ` of a wire code needs, in addition, an upper bound on `S`
in terms of `ℓ`; for instance `S ≤ ℓ` gives at most `14000 (ℓ + 1)^5` ticks. -/
theorem bitDecideT_time_le_inputBits (I : BInstance n m) (hI : I.WellFormed) :
    (bitDecideT I).time ≤ 14000 * (I.inputBits + 1) ^ 5 := by
  obtain ⟨hn, hm⟩ := I.card_le_inputBits
  have h := bitDecideT_time_le I hI I.inputBits I.lenLe_inputBits
  set S := I.inputBits
  set T := S + 1 with hT
  have hT1 : 1 ≤ T := by omega
  have e1 : opBound S = 17 * T ^ 2 := rfl
  have e2 : opBound (3 * S + 1) ≤ 153 * T ^ 2 := by
    unfold opBound
    nlinarith
  have e3 : opBound (1 + n * (6 * (3 * S + 1) + 3)) ≤ 6800 * T ^ 4 := by
    have : 1 + n * (6 * (3 * S + 1) + 3) + 1 ≤ 20 * T ^ 2 := by nlinarith
    unfold opBound
    calc 17 * (1 + n * (6 * (3 * S + 1) + 3) + 1) ^ 2 ≤ 17 * (20 * T ^ 2) ^ 2 := by gcongr
      _ = 6800 * T ^ 4 := by ring
  have e4 : opBound (1 + (n + 1) * (6 * (3 * S + 1) + 3)) ≤ 6800 * T ^ 4 := by
    have : 1 + (n + 1) * (6 * (3 * S + 1) + 3) + 1 ≤ 20 * T ^ 2 := by nlinarith
    unfold opBound
    calc 17 * (1 + (n + 1) * (6 * (3 * S + 1) + 3) + 1) ^ 2 ≤ 17 * (20 * T ^ 2) ^ 2 := by
          gcongr
      _ = 6800 * T ^ 4 := by ring
  have hnT : n ≤ T := by omega
  have hmT : m + 1 ≤ T := by omega
  have hmT' : m ≤ T := by omega
  calc (bitDecideT I).time
      ≤ n * ((m + 1) * (17 * T ^ 2) + m * (153 * T ^ 2)) +
          n * (153 * T ^ 2 + 6800 * T ^ 4) + 6800 * T ^ 4 := by
        rw [← e1]; refine h.trans ?_; gcongr
    _ ≤ T * (T * (17 * T ^ 2) + T * (153 * T ^ 2)) + T * (153 * T ^ 2 + 6800 * T ^ 4) +
          6800 * T ^ 4 := by gcongr
    _ ≤ 14000 * T ^ 5 := by
        have h3 : T ^ 3 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by omega)
        have h4 : T ^ 4 ≤ T ^ 5 := Nat.pow_le_pow_right hT1 (by omega)
        nlinarith

end CSLibExt.Algorithms.Lean.MechanismDesign.GeneralizedWelfare.BitCost

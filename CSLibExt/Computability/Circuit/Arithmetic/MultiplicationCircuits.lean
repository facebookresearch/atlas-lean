/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Circuit.Arithmetic.RippleCarry
import Cslib.Computability.Circuit.Simulation

/-!
# Quadratic-size NAND circuits for multiplication

Following Boaz Barak, *Introduction to Theoretical Computer Science*, §4.2, Theorem 4.8
(p. 168), form the shifted partial products and sum them with ripple-carry adders.
We compute each partial product bit with an AND gate and obtain zero for padding and carry-in
by XORing an input with itself. Finally we replace each arithmetic gate by at most four NANDs.
At width zero the circuit is empty.
-/

@[expose] public section

namespace Cslib.Circuits

local notation "NandBasis" => (Signature.mk Unit (fun _ => 2))
local notation "nandEval" => (fun (_ : Unit) (v : Fin 2 → Bool) => !(v 0 && v 1))

/-- **Inputs for unsigned multiplication.** Two $n$-bit words occupy consecutive blocks of
$n$ input positions, each in least-significant-bit-first order.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
§4.2, Theorem 4.8, which takes the binary representations of the two factors as input; the
least-significant-bit-first layout of the two blocks is this definition's convention. -/
def mulInput {n : ℕ} (x y : BitVec n) (i : Fin (2 * n)) : Bool :=
  if i.val < n then x.getLsbD i.val else y.getLsbD (i.val - n)

namespace Multiplication

private def nandLine {m g : ℕ} (u v : Wire m g) : Line NandBasis m g :=
  ⟨(), fun j => if j.val = 0 then u else v⟩

-- The XOR gadget shares its first gate between the two middle gates.
private def gadget : ArithGate → Circuit NandBasis 2 1
  | .xor =>
    let p := Program.empty.gate (nandLine (.input 0) (.input 1))
    let q := p.gate (nandLine (.input 0) (.gate 0))
    let r := q.gate (nandLine (.input 1) (.gate 0))
    ⟨r.gate (nandLine (.gate 1) (.gate 2)), fun _ => .gate 3⟩
  | .and => ⟨(Program.empty.gate (nandLine (.input 0) (.input 1))).gate
      (nandLine (.gate 0) (.gate 0)), fun _ => .gate 1⟩
  | .or => ⟨((Program.empty.gate (nandLine (.input 0) (.input 0))).gate
      (nandLine (.input 1) (.input 1))).gate (nandLine (.gate 0) (.gate 1)), fun _ => .gate 2⟩

private theorem gadget_correct (op : ArithGate) :
    (gadget op).Computes nandEval (single (arithInterpretation op)) := by
  intro v
  have hv : v = fun i => if i.val = 0 then v 0 else v 1 := by
    funext i
    split_ifs with h <;> congr 1 <;> apply Fin.ext <;> omega
  rw [hv]
  funext j
  cases op <;> cases v 0 <;> cases v 1 <;> rfl

variable {n : ℕ}

-- One AND for each bit of the multiplicand, all reading multiplier bit k.
private def maskProgram (k : Fin n) : (t : ℕ) → t ≤ n → Program arithSignature (2 * n) t
  | 0, _ => .empty
  | t + 1, ht => (maskProgram k t (by omega)).gate
      (binLine .and (.input ⟨t, by omega⟩) (.input ⟨n + k.val, by omega⟩))

private theorem maskProgram_eval (k : Fin n) (x y : BitVec n) (t : ℕ) (ht : t ≤ n)
    (i : Fin t) : (maskProgram k t ht).eval arithInterpretation (mulInput x y) i =
      (x.getLsbD i.val && y.getLsbD k.val) := by
  induction t with
  | zero => exact i.elim0
  | succ t ih =>
    induction i using Fin.lastCases with
    | cast i => exact (Program.eval_gate_castSucc ..).trans (ih (by omega) i)
    | last =>
      rw [maskProgram, Program.eval_gate_last, binLine_eval]
      simp [arithInterpretation, mulInput, show t < n by omega]

-- The last gate supplies zero, including for the adder's carry input. Shifts are just wiring.
private def row (k : Fin n) : Circuit arithSignature (2 * n) (2 * n + 1) where
  program := (maskProgram k n le_rfl).gate
    (binLine .xor (.input ⟨k.val, by omega⟩) (.input ⟨k.val, by omega⟩))
  outputs i := if h : k.val ≤ i.val ∧ i.val - k.val < n then
      .gate (Fin.castSucc ⟨i.val - k.val, h.2⟩)
    else .gate (Fin.last n)

private def rowValue (k : Fin n) (x y : BitVec n) : BitVec (2 * n) :=
  if y.getLsbD k.val then x.setWidth (2 * n) <<< k.val else 0

private theorem row_eval (k : Fin n) (x y : BitVec n) (i : Fin (2 * n + 1)) :
    (row k).eval arithInterpretation (mulInput x y) i = (rowValue k x y).getLsbD i.val := by
  simp only [Circuit.eval, Function.comp_apply, row, Program.trace]
  split_ifs with h
  · rw [Wire.elim_gate, Program.eval_gate_castSucc, maskProgram_eval]
    have hi : i.val < 2 * n := by omega
    unfold rowValue
    cases y.getLsbD k.val <;> simp [hi, Nat.not_lt.mpr h.1]
  · rw [Wire.elim_gate, Program.eval_gate_last, binLine_eval]
    unfold rowValue
    have hz : i.val < k.val ∨ n ≤ i.val - k.val := by omega
    rcases hz with hlt | hge
    · cases y.getLsbD k.val <;> simp [arithInterpretation, hlt]
    · cases y.getLsbD k.val <;> simp [arithInterpretation, BitVec.getLsbD_of_ge x _ hge]

-- Concatenate the accumulator with a row (including its trailing zero) to feed the adder.
private def adderPin {w : ℕ} (j : Fin (2 * w + 1)) : Fin (w + (w + 1)) :=
  if h : j.val < w then Fin.castAdd (w + 1) ⟨j.val, h⟩
  else Fin.natAdd w ⟨j.val - w, by omega⟩

private def addRow {m w : ℕ} (a : Circuit arithSignature m w)
    (b : Circuit arithSignature m (w + 1)) : Circuit arithSignature m w :=
  ((rippleCarryAdder w).comp ((a.append b).comapOutputs adderPin)).comapOutputs Fin.castSucc

private theorem addRow_eval {m w : ℕ} (a : Circuit arithSignature m w)
    (b : Circuit arithSignature m (w + 1)) (v : Fin m → Bool) (x y : BitVec w)
    (ha : ∀ i, a.eval arithInterpretation v i = x.getLsbD i.val)
    (hb : ∀ i, b.eval arithInterpretation v i = y.getLsbD i.val) (i : Fin w) :
    (addRow a b).eval arithInterpretation v i = (x + y).getLsbD i.val := by
  have pins : Fin.append (a.eval arithInterpretation v) (b.eval arithInterpretation v) ∘
      adderPin = rcaInput x y false := by
    funext j
    simp only [Function.comp_apply, adderPin, rcaInput]
    split_ifs with h h'
    · rw [Fin.append_left, ha]
    · rw [Fin.append_right, hb]
    · rw [Fin.append_right, hb, BitVec.getLsbD_of_ge y _ (by dsimp; omega)]
  simp only [addRow, Circuit.eval_comapOutputs, Function.comp_apply, Circuit.eval_comp,
    Circuit.eval_append, pins]
  rw [show i.castSucc = (⟨i.val, by omega⟩ : Fin (w + 1)) from Fin.ext rfl,
    rippleCarryAdder_sum x y false i.val i.isLt]
  simp [BitVec.adc_spec]

-- After row k the accumulator represents the product with the lowest k + 1 multiplier bits.
private def partialProduct (n : ℕ) : (k : ℕ) → k < n → Circuit arithSignature (2 * n) (2 * n)
  | 0, hk => (row ⟨0, hk⟩).comapOutputs Fin.castSucc
  | k + 1, hk => addRow (partialProduct n k (by omega)) (row ⟨k + 1, hk⟩)

private theorem partialProduct_eval (x y : BitVec n) (k : ℕ) (hk : k < n) (i : Fin (2 * n)) :
    (partialProduct n k hk).eval arithInterpretation (mulInput x y) i =
      (BitVec.mulRec (x.setWidth (2 * n)) (y.setWidth (2 * n)) k).getLsbD i.val := by
  induction k generalizing i with
  | zero =>
    rw [partialProduct, Circuit.eval_comapOutputs, Function.comp_apply, row_eval,
      BitVec.mulRec_zero_eq]
    simp [rowValue, show 0 < 2 * n by omega]
  | succ k ih =>
    rw [partialProduct, addRow_eval _ _ _ _ _ (fun j => ih (by omega) j) (row_eval _ x y),
      BitVec.mulRec_succ_eq]
    simp [rowValue, show k + 1 < 2 * n by omega]

private theorem partialProduct_size (k : ℕ) (hk : k < n) :
    (partialProduct n k hk).size ≤ (k + 1) * (12 * n) := by
  induction k with
  | zero => change n + 1 ≤ 1 * (12 * n); omega
  | succ k ih =>
    change (partialProduct n k _).size + (n + 1) + 5 * (2 * n) ≤ _
    rw [Nat.succ_mul (k + 1) (12 * n)]
    have := ih (by omega)
    omega

private def arithMultiplier : (n : ℕ) → Circuit arithSignature (2 * n) (2 * n)
  | 0 => Circuit.id _ 0
  | k + 1 => partialProduct (k + 1) k (Nat.lt_succ_self k)

end Multiplication

open Multiplication

/-- **Grade-school NAND multiplier.** This circuit forms and sums the shifted partial products
of two unsigned $n$-bit operands. Each input block and the $2n$ output wires are in increasing
order of bit significance. At $n=0$ the circuit is empty.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
§4.2, Theorem 4.8, p. 168, which asserts that a quadratic-size circuit exists; this particular
circuit is the construction of this file. -/
@[no_expose] def nandMultiplier (n : ℕ) : Circuit NandBasis (2 * n) (2 * n) :=
  let a := arithMultiplier n
  ⟨a.program.simulateProgram gadget, a.program.simulateRenaming gadget ∘ a.outputs⟩

/-- **Size and output bits of the grade-school multiplier.** The circuit uses at most
$48n^2$ NAND gates and returns bit $i$ of the natural-number product for each $i<2n$,
least significant bit first.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
§4.2, Theorem 4.8, p. 168, for the quadratic order of growth; the explicit constant is proved
here. -/
theorem nandMultiplier_spec (n : ℕ) :
    (nandMultiplier n).size ≤ 48 * n ^ 2 ∧ ∀ (x y : BitVec n) (i : Fin (2 * n)),
      (nandMultiplier n).eval nandEval (mulInput x y) i =
        (x.toNat * y.toNat).testBit i.val := by
  cases n with
  | zero => exact ⟨le_rfl, fun _ _ i => i.elim0⟩
  | succ k =>
    let n := k + 1
    let a := partialProduct n k (Nat.lt_succ_self k)
    constructor
    · have h : a.size ≤ n * (12 * n) := partialProduct_size k (Nat.lt_succ_self k)
      calc (nandMultiplier n).size = a.program.cost (fun op => (gadget op).size) := rfl
           _ ≤ a.program.cost (fun _ => 4) := a.program.cost_mono (fun op => by cases op <;> decide)
           _ = 4 * a.size := a.program.cost_const 4
           _ ≤ 4 * (n * (12 * n)) := Nat.mul_le_mul_left _ h
           _ = 48 * n ^ 2 := by simp [pow_two, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    · intro x y i
      have hs := a.program.trace_simulate gadget gadget_correct (mulInput x y)
      calc
        (nandMultiplier n).eval _ _ i = a.eval arithInterpretation (mulInput x y) i :=
          congrFun hs (a.outputs i)
        _ = _ := by
          rw [partialProduct_eval, BitVec.mulRec_eq_mul_signExtend_setWidth,
            BitVec.setWidth_setWidth_of_le y (show k + 1 ≤ 2 * n by dsimp [n]; omega),
            BitVec.setWidth_eq]
          have hprod : x.toNat * y.toNat < 2 ^ (2 * n) := by
            rw [two_mul, pow_add]
            exact Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt
          rw [← BitVec.testBit_toNat, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by omega),
            BitVec.toNat_setWidth_of_le (by omega), Nat.mod_eq_of_lt hprod]

/-- **Multiplication using NAND circuits.** There is a constant $c$ such that for every $n$,
including zero, a straight-line circuit of at most $c n^2$ binary NAND gates takes the bits of
two unsigned $n$-bit words as its only inputs and outputs all $2n$ bits of their product.
Each input word and the output are ordered least significant bit first.

Source: B. Barak, [*Introduction to Theoretical Computer
Science*](https://files.boazbarak.org/introtcs/lnotes_book.pdf), version of 6 December 2023,
§4.2, Theorem 4.8, p. 168. -/
theorem exists_nandMultiplier_quadratic :
    ∃ c : ℕ, ∀ n : ℕ, ∃ C : Circuit NandBasis (2 * n) (2 * n), C.size ≤ c * n ^ 2 ∧
      ∀ (x y : BitVec n) (i : Fin (2 * n)),
        C.eval nandEval (mulInput x y) i = (x.toNat * y.toNat).testBit i.val :=
  ⟨48, fun n => ⟨nandMultiplier n, nandMultiplier_spec n⟩⟩

end Cslib.Circuits

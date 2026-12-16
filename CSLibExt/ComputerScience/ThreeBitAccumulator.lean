/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.ComputerScience.ResetEnableRegister

/-!
# The instruction step of a three-bit accumulator

A one-register machine stores a three-bit word, read as an unsigned number in `{0, …, 7}`. On a
rising edge it samples a reset bit, an enable bit and a three-bit operand: a high reset writes
zero, otherwise a high enable writes the sum of the stored word and the operand modulo `8`, and
otherwise the stored word is kept. It is a reset-enable register whose data input is the sum of
its stored word and the operand.

## Main definitions

* `Cslib.ThreeBitAccumulator.step`: the word stored after one rising edge.

## References

* [Cornell CS 3410, *Processors* (§Data Path, §Instruction)][cornell-cs3410-2026sp-processors]:
  registers with an enable input fed from an adder, and an external interface of enable bits and
  immediate data read as an instruction.
* [Cornell CS 3410, *Numbers* (§Binary Numbers, §Addition)][cornell-cs3410-2026sp-numbers]:
  binary place values and long addition with carry.
-/

@[expose] public section

namespace Cslib.ThreeBitAccumulator

/-- **Instruction step of a three-bit accumulator.** For a stored word `a`, a sampled reset bit
`r`, a sampled enable bit `e` and a sampled operand `x`, all three-bit words read as unsigned
numbers in `{0, …, 7}`, the word stored after the edge is `0` when `r` is true, `a + x` when `r`
is false and `e` is true, and `a` when both are false. The sum of two `BitVec 3` words drops the
carry out of the top bit, so it is `(a + x) mod 8`. With `r` false, `e` true reads as the
instruction ADD with operand `x`, and `e` false as HOLD, which ignores `x`; a true `r` overrides
either.

Source: [Cornell CS 3410, *Processors* (§Data Path, §Instruction)][cornell-cs3410-2026sp-processors]
and [Cornell CS 3410, *Numbers* (§Binary Numbers, §Addition)][cornell-cs3410-2026sp-numbers]. The
sources do not define this one-register machine: the step is defined here from their register
with an enable input fed by an adder, their external interface of enable bits and immediate data,
and binary addition; the reset and its priority over enable are those of the reset-enable
register. -/
def step (a : BitVec 3) (r e : Bool) (x : BitVec 3) : BitVec 3 :=
  ResetEnableRegister.next a r e (a + x)

theorem step_reset (a : BitVec 3) (e : Bool) (x : BitVec 3) : step a true e x = 0 :=
  ResetEnableRegister.next_reset a e (a + x)

theorem step_add (a x : BitVec 3) : step a false true x = a + x :=
  ResetEnableRegister.next_load a (a + x)

theorem step_hold (a x : BitVec 3) : step a false false x = a :=
  ResetEnableRegister.next_hold a (a + x)

theorem toNat_step_add (a x : BitVec 3) :
    (step a false true x).toNat = (a.toNat + x.toNat) % 8 := by
  rw [step_add, BitVec.toNat_add]

theorem step_eq_next (a : BitVec 3) (r e : Bool) (x : BitVec 3) :
    step a r e x = ResetEnableRegister.next a r e (a + x) :=
  rfl

end Cslib.ThreeBitAccumulator

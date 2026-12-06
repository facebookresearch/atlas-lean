/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Init.Data.BitVec.Basic

/-!
# A rising-edge register with synchronous reset and enable

A `w`-bit register whose bits share one clock stores a word. On a rising edge it samples reset,
enable and data: a high reset writes the all-zero word, otherwise a high enable writes the data
word, and otherwise the stored word is kept. Reset takes priority over enable. Between rising
edges the stored word does not change. Time is discrete: the step from `n` to `n + 1` is a rising
edge when the clock is low at `n` and high at `n + 1`, and the inputs are sampled at `n + 1`.
No power-on value is prescribed: the run starts from an arbitrary word.

## Main definitions

* `Cslib.ResetEnableRegister.next`: the next-state function of one rising edge.
* `Cslib.ResetEnableRegister.risingEdge`: whether a step of the clock is a rising edge.
* `Cslib.ResetEnableRegister.run`: the stored word at each step of a clocked run.

## References

* AMD, *7 Series FPGA and Zynq-7000 SoC Libraries Guide*, UG953 (2023.1), FDRE, Introduction
  and Logic Table: reset, load and hold for one bit, using only the clocked input behavior.
* Cornell CS 3410, Stateful Logic, Register: parallel flip-flops sharing a clock store a word.
-/

@[expose] public section

namespace Cslib.ResetEnableRegister

/-- **Next state of a reset-enable register.** For a stored word `q`, sampled reset `r`, sampled
enable `e` and sampled data word `d` of width `w`, the word stored after the edge is the all-zero
word when `r` is true, `d` when `r` is false and `e` is true, and `q` when both are false. -/
def next {w : Nat} (q : BitVec w) (r e : Bool) (d : BitVec w) : BitVec w :=
  if r then 0 else if e then d else q

/-- The step from `n` to `n + 1` of the clock `clock` is a rising edge: the clock is false at
`n` and true at `n + 1`. -/
def risingEdge (clock : Nat → Bool) (n : Nat) : Bool :=
  !clock n && clock (n + 1)

/-- **Clocked run of a reset-enable register.** The word stored at step `n`, starting from the
word `q₀` at step `0`: when the step from `n` to `n + 1` is a rising edge of `clock`, the word at
`n + 1` is `next` applied to the word at `n` and to `reset`, `enable` and `data` sampled at
`n + 1`; otherwise the word at `n + 1` is the word at `n`. -/
def run {w : Nat} (clock reset enable : Nat → Bool) (data : Nat → BitVec w) (q₀ : BitVec w) :
    Nat → BitVec w
  | 0 => q₀
  | n + 1 =>
    if risingEdge clock n then
      next (run clock reset enable data q₀ n) (reset (n + 1)) (enable (n + 1)) (data (n + 1))
    else run clock reset enable data q₀ n

theorem next_reset {w : Nat} (q : BitVec w) (e : Bool) (d : BitVec w) : next q true e d = 0 := by
  simp [next]

theorem next_load {w : Nat} (q d : BitVec w) : next q false true d = d := by
  simp [next]

theorem next_hold {w : Nat} (q d : BitVec w) : next q false false d = q := by
  simp [next]

theorem risingEdge_iff (clock : Nat → Bool) (n : Nat) :
    risingEdge clock n = true ↔ clock n = false ∧ clock (n + 1) = true := by
  simp [risingEdge]

theorem run_zero {w : Nat} (clock reset enable : Nat → Bool) (data : Nat → BitVec w)
    (q₀ : BitVec w) : run clock reset enable data q₀ 0 = q₀ := rfl

theorem run_succ {w : Nat} (clock reset enable : Nat → Bool) (data : Nat → BitVec w)
    (q₀ : BitVec w) (n : Nat) :
    run clock reset enable data q₀ (n + 1) =
      if clock n = false ∧ clock (n + 1) = true then
        next (run clock reset enable data q₀ n) (reset (n + 1)) (enable (n + 1)) (data (n + 1))
      else run clock reset enable data q₀ n := by
  rw [run]
  by_cases h : clock n = false ∧ clock (n + 1) = true
  · rw [if_pos ((risingEdge_iff clock n).2 h), if_pos h]
  · rw [if_neg (fun h' => h ((risingEdge_iff clock n).1 h')), if_neg h]

end Cslib.ResetEnableRegister

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Init.Data.BitVec.Basic

namespace ResetEnableRegister

/-- **A rising-edge register with synchronous reset and enable.** For positive width `w`,
the word transition `R` resets to the all-zero word when reset is high, otherwise loads
the sampled data when enabled, and otherwise holds the previous word. Reset takes
priority regardless of enable. All bits share the clock `clock`: the step from `n` to
`n + 1` is a rising edge exactly when the clock changes from false to true. Inputs are
sampled at `n + 1` on that edge; the stored word is unchanged at every other step.
The initial word `q₀` is arbitrary, so no power-on value is prescribed.

Sources: AMD, *7 Series FPGA and Zynq-7000 SoC Libraries Guide*, UG953 (2023.1),
[FDRE, Introduction and Logic Table](https://docs.amd.com/r/2023.1-English/ug953-vivado-7series-libraries/FDRE),
using only clocked input behavior; Cornell CS 3410,
[Stateful Logic, Register](https://www.cs.cornell.edu/courses/cs3410/2026sp/notes/state.html#register),
for parallel flip-flops sharing a clock. -/
public theorem_wanted exists_register (w : Nat) (hw : 1 ≤ w) :
    ∃ R : BitVec w → Bool → Bool → BitVec w → BitVec w,
      (∀ (q : BitVec w) (e : Bool) (d : BitVec w), R q true e d = 0) ∧
      (∀ (q d : BitVec w), R q false true d = d) ∧
      (∀ (q d : BitVec w), R q false false d = q) ∧
      ∀ (clock reset enable : Nat → Bool) (data : Nat → BitVec w) (q₀ : BitVec w),
        ∃ q : Nat → BitVec w, q 0 = q₀ ∧
          ∀ n : Nat, q (n + 1) =
            if clock n = false ∧ clock (n + 1) = true then
              R (q n) (reset (n + 1)) (enable (n + 1)) (data (n + 1))
            else q n

end ResetEnableRegister

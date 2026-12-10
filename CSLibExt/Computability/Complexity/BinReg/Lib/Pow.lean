/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test

/-!
# Powers

`pow2Prog` computes powers of two by repeated doubling, and `powProg` computes powers by
repeated multiplication.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Powers of two.** Register `121` becomes `2` to the power of register `120`; registers `120`
to `127` may be clobbered. -/
def pow2Prog : Stmt 128 := skip

/-- **Specification of `pow2Prog`.** -/
theorem pow2_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hk : σ 120 ≤ K) :
    WP pow2Prog σ (4 * K + 8) fun σ' => σ' 121 = 2 ^ σ 120 ∧ Frame 120 σ σ' := by
  sorry

/-- **Powers.** Register `114` becomes register `112` to the power of register `113`; registers
`112` to `127` may be clobbered. -/
def powProg : Stmt 128 := skip

/-- **Specification of `powProg`.** -/
theorem pow_spec {K E : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 112 < 2 ^ K) (he : σ 113 ≤ E) :
    WP powProg σ ((E + 1) * (6 * K + 16)) fun σ' =>
      σ' 114 = σ 112 ^ σ 113 ∧ Frame 112 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

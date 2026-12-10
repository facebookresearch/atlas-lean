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
# Division with remainder

`divModProg` divides register `120` by register `121` by binary long division, in a number of
steps linear in the bit length of register `120`.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Division with remainder.** Registers `122` and `123` become the quotient and the remainder
of register `120` divided by register `121`; registers `120` to `127` may be clobbered. -/
def divModProg : Stmt 128 := skip

/-- **Specification of `divModProg`.** -/
theorem divMod_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hd : 0 < σ 121) (ha : σ 120 < 2 ^ K) :
    WP divModProg σ (20 * K + 20) fun σ' =>
      σ' 122 = σ 120 / σ 121 ∧ σ' 123 = σ 120 % σ 121 ∧ Frame 120 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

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
# Bit length

`sizeProg` computes `Nat.size` of register `120` by repeated halving.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Bit length.** Register `121` becomes `Nat.size` of register `120`; registers `120` to `127`
may be clobbered. -/
def sizeProg : Stmt 128 := skip

/-- **Specification of `sizeProg`.** -/
theorem size_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hx : σ 120 < 2 ^ K) :
    WP sizeProg σ (4 * K + 8) fun σ' => σ' 121 = Nat.size (σ 120) ∧ Frame 120 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

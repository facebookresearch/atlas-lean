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
# Integer square roots

`sqrtProg` computes `Nat.sqrt` of register `112` by counting up.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function

/-- **Integer square root.** Register `113` becomes `Nat.sqrt` of register `112`; registers `112`
to `127` may be clobbered. -/
def sqrtProg : Stmt 128 := skip

/-- **Specification of `sqrtProg`.** -/
theorem sqrt_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hv : σ 112 + 1 ≤ K) :
    WP sqrtProg σ ((K + 2) * (6 * K + 24)) fun σ' =>
      σ' 113 = Nat.sqrt (σ 112) ∧ Frame 112 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

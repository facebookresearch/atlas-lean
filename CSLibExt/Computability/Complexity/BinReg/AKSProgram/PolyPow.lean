/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.Normalize
public import CSLibExt.Computability.Complexity.BinReg.Lib.Pow
public import CSLibExt.Computability.Complexity.BinReg.Lib.Test

/-!
# The packed AKS congruences

`ppowProg` raises a packed polynomial to a power by repeated squaring (`polyPowLoop`),
`pcProg` runs the packed congruence test `polyCheckRef`, and `congProg` runs it for every `a`
in a range.
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Repeated squaring of packed polynomials.** Register `103` becomes
`polyPowLoop n r pw fuel e base acc` for `n, r, pw, fuel, e, base, acc` in registers
`96, 97, 98, 100, 101, 102, 103`, where register `99` holds `pw ^ r`; registers `96` to `127`
may be clobbered. -/
def ppowProg : Stmt 128 := skip

/-- **Specification of `ppowProg`.** -/
theorem ppow_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 96) (hn' : σ 96 < 2 ^ K)
    (hr : σ 97 ≤ K) (hpw : 0 < σ 98) (hpw' : σ 98 < 2 ^ K) (hPR : σ 99 = σ 98 ^ σ 97)
    (hK : σ 99 * σ 99 < 2 ^ K) (hf : σ 100 ≤ K) (hb : σ 102 < σ 99) (ha : σ 103 < σ 99) :
    WP ppowProg σ (500 * (K + 1) ^ 3) fun σ' =>
      σ' 103 = polyPowLoop (σ 96) (σ 97) (σ 98) (σ 100) (σ 101) (σ 102) (σ 103) ∧
        Frame 96 σ σ' := by
  sorry

/-- **The packed congruence test.** Register `94` becomes `1` if `polyCheckRef n r a` holds and
`0` otherwise, for `n, r, a` in registers `88, 89, 93`, where registers `90, 91, 92` hold
`2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `88` to `127` may be
clobbered. -/
def pcProg : Stmt 128 := skip

/-- **Specification of `pcProg`.** -/
theorem pc_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 88) (hn' : σ 88 < 2 ^ K)
    (hr : 0 < σ 89) (hr' : σ 89 ≤ K) (hpw : σ 90 = 2 ^ width (σ 88) (σ 89))
    (hPR : σ 91 = σ 90 ^ σ 89) (hK : σ 91 * σ 91 + K < 2 ^ K) (hS : σ 92 = Nat.size (σ 88))
    (hSK : σ 92 ≤ K) (ha : σ 93 ≤ K) :
    WP pcProg σ (1000 * (K + 1) ^ 3) fun σ' =>
      σ' 94 = (polyCheckRef (σ 88) (σ 89) (σ 93)).toNat ∧ Frame 88 σ σ' := by
  sorry

/-- **The congruence loop.** Register `87` becomes `0` exactly when `polyCheckRef n r a` holds
for every `a` in `List.range' 1 cb`, for `n, r, cb` in registers `80, 81, 85`, where registers
`82, 83, 84` hold `2 ^ width n r`, its `r`-th power and `Nat.size n`; registers `80` to `127`
may be clobbered. -/
def congProg : Stmt 128 := skip

/-- **Specification of `congProg`.** -/
theorem cong_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 80) (hn' : σ 80 < 2 ^ K)
    (hr : 0 < σ 81) (hr' : σ 81 ≤ K) (hpw : σ 82 = 2 ^ width (σ 80) (σ 81))
    (hPR : σ 83 = σ 82 ^ σ 81) (hK : σ 83 * σ 83 + K < 2 ^ K) (hS : σ 84 = Nat.size (σ 80))
    (hSK : σ 84 ≤ K) (hcb : σ 85 ≤ K) :
    WP congProg σ (2000 * (K + 1) ^ 4) fun σ' =>
      decide (σ' 87 = 0) = (List.range' 1 (σ 85)).all (polyCheckRef (σ 80) (σ 81)) ∧
        Frame 80 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.BinReg.Lib.DivMod
public import CSLibExt.Computability.Complexity.BinReg.Lib.Mul
public import CSLibExt.Computability.Complexity.BinReg.AKSProgram.ModelPoly

/-!
# Packed polynomial normal forms and products

`normProg` computes the normal form `normalize` of a packed polynomial coefficient by
coefficient, and `pmmProg` multiplies two packed polynomials modulo `X ^ r - 1` and `n`
(`polyMulMod`).
-/

@[expose] public section

namespace Cslib.Complexity.BinReg

open Function Cslib.Algorithms.Lean.AKS.Ref Cslib.Complexity.BinReg.AKSModel

/-- **Normal forms of packed polynomials.** Register `116` becomes `normalize n r pw s` for
`n, pw, r, s` in registers `112, 113, 114, 115`; registers `112` to `127` may be clobbered. -/
def normProg : Stmt 128 := skip

/-- **Specification of `normProg`.** -/
theorem norm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 112) (hn' : σ 112 < 2 ^ K)
    (hpw : 0 < σ 113) (hpw' : σ 113 < 2 ^ K) (hr : σ 114 ≤ K) (hs : σ 115 < 2 ^ K) :
    WP normProg σ (100 * (K + 1) ^ 2) fun σ' =>
      σ' 116 = normalize (σ 112) (σ 114) (σ 113) (σ 115) ∧ Frame 112 σ σ' := by
  sorry

/-- **Products of packed polynomials.** Register `110` becomes `polyMulMod n r pw a b` for
`n, r, pw, a, b` in registers `104, 105, 106, 108, 109`, where register `107` holds `pw ^ r`;
registers `104` to `127` may be clobbered. -/
def pmmProg : Stmt 128 := skip

/-- **Specification of `pmmProg`.** -/
theorem pmm_spec {K : ℕ} {σ : Rg} (hc : Consts σ) (hn : 0 < σ 104) (hn' : σ 104 < 2 ^ K)
    (hr : σ 105 ≤ K) (hpw : 0 < σ 106) (hpw' : σ 106 < 2 ^ K) (hPR : σ 107 = σ 106 ^ σ 105)
    (hK : σ 107 * σ 107 < 2 ^ K) (ha : σ 108 < σ 107) (hb : σ 109 < σ 107) :
    WP pmmProg σ (200 * (K + 1) ^ 2) fun σ' =>
      σ' 110 = polyMulMod (σ 104) (σ 105) (σ 106) (σ 108) (σ 109) ∧ Frame 104 σ σ' := by
  sorry

end Cslib.Complexity.BinReg

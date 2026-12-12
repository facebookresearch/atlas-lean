/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.IntegralWeierstrassPointNegativeValuationPair

open MetaMathlibExt

example {K : Type*} [Field K] (W : WeierstrassCurve.Affine K) [W.IsElliptic]
    (v : AddValuation K (WithTop ℤ)) (h₁ : 0 ≤ v W.a₁) (h₂ : 0 ≤ v W.a₂)
    (h₃ : 0 ≤ v W.a₃) (h₄ : 0 ≤ v W.a₄) (h₆ : 0 ≤ v W.a₆)
    (x y : K) (h : W.Equation x y) (hx : 0 ≤ v x) : 0 ≤ v y := by
  rcases integral_weierstrass_point_negative_valuation_pair W v h₁ h₂ h₃ h₄ h₆ x y h with
    H | ⟨n, hn, H, _⟩
  · exact H.2
  · rw [H, ← WithTop.coe_zero, WithTop.coe_le_coe] at hx; omega

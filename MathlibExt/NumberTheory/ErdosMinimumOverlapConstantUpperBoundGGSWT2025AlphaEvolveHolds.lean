/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapConstantUpperBoundYKLBMWKCZGS2026TTTDiscoverHolds

import Mathlib.Tactic.NormNum

/-! # The AlphaEvolve upper bound $0.380924$ for minimum overlap

The AlphaEvolve upper bound $C_{1b} \le 0.380924$ of Georgiev, Gómez-Serrano, Tao and Wagner
(2025) follows from the $0.380876$ upper bound of Yuksekgonul et al., *Learning to Discover at
Test Time* (2026), arXiv:2601.16175, proved in
`MathlibExt.NumberTheory.ErdosMinimumOverlapConstantUpperBoundYKLBMWKCZGS2026TTTDiscoverHolds`,
because $0.380876 \le 0.380924$. No data of the AlphaEvolve construction are used here.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

/-- **AlphaEvolve upper bound for the minimum-overlap constant (statement).** The statement that
the continuous Erdős minimum-overlap constant $C_{1b}$ satisfies $C_{1b} \le 0.380924$.

Source: Georgiev--Gómez-Serrano--Tao--Wagner 2025; Optimization Problems, Constant 1b. -/
def upperBound_GGSWT2025_AlphaEvolve : Prop := C₁ᵦ ≤ (380924 : ℝ) / 1000000

/-- **AlphaEvolve upper bound for the minimum-overlap constant.** The continuous Erdős
minimum-overlap constant $C_{1b}$ satisfies $C_{1b} \le 0.380924$.

Source: Georgiev--Gómez-Serrano--Tao--Wagner 2025 and Optimization Problems 1b. -/
public theorem upperBound_GGSWT2025_AlphaEvolve_holds :
  upperBound_GGSWT2025_AlphaEvolve :=
  le_trans upperBound_YKLBMWKCZGS2026_TTTDiscover_holds (by norm_num)

end MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

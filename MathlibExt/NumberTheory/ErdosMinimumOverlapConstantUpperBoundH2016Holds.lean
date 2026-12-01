/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.ErdosMinimumOverlapConstantUpperBoundYKLBMWKCZGS2026TTTDiscoverHolds

import Mathlib.Tactic.NormNum

/-! # The upper bound $0.380926$ for minimum overlap

Optimization Problems, Constant 1b, lists $0.380926$ for Haugland 2016. Haugland's best step
function, with 51 steps, gives $0.3809268534330870$ (arXiv:1609.08000), which is above
$0.380926$, so it does not prove the inequality stated here. The inequality follows from the
$0.380876$ upper bound of Yuksekgonul et al., *Learning to Discover at Test Time* (2026),
arXiv:2601.16175, proved in
`MathlibExt.NumberTheory.ErdosMinimumOverlapConstantUpperBoundYKLBMWKCZGS2026TTTDiscoverHolds`,
because $0.380876 \le 0.380926$.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

/-- **Statement of the $0.380926$ upper bound for the minimum-overlap constant.** The
proposition that the continuous Erdős minimum-overlap constant $C_{1b}$ satisfies
$C_{1b} \le 0.380926$.

Source: Optimization Problems, Constant 1b, which lists $0.380926$ for Haugland 2016.
Haugland's construction gives $0.3809268534330870$ (arXiv:1609.08000), so it does not reach
this bound. -/
def upperBound_H2016 : Prop := C₁ᵦ ≤ (380926 : ℝ) / 1000000

/-- **The $0.380926$ upper bound for the minimum-overlap constant.** The continuous Erdős
minimum-overlap constant $C_{1b}$ satisfies $C_{1b} \le 0.380926$.

Source: Optimization Problems 1b, which lists $0.380926$ for Haugland 2016, whose construction
gives $0.3809268534330870$ (arXiv:1609.08000). This inequality follows from the $0.380876$ upper
bound of Yuksekgonul et al. 2026 (arXiv:2601.16175), as described in the module documentation. -/
public theorem upperBound_H2016_holds : upperBound_H2016 :=
  le_trans upperBound_YKLBMWKCZGS2026_TTTDiscover_holds (by norm_num)

end MathlibExt.NumberTheory.ErdosMinimumOverlapConstantWanted

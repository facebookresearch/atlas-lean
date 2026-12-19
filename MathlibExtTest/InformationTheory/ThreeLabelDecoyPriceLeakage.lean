/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ThreeLabelDecoyPriceLeakage
import Mathlib.Tactic

open InformationTheory

-- With genuine masses 1/2, 1/3, 1/6 and prices 0,1,3 the rare expensive label sets
-- the sharp constant. The two other point-mass restrictions are strictly slack.
example (K : ℝ) :
    (∀ x y z : ℝ, 0≤x → 0≤y → 0≤z → x+y+z=1 →
      |x*0+y*1+z*3-((1/2)*0+(1/3)*1+(1/6)*3)| ≤
      K*(|(1/2)*y-(1/3)*x|+|(1/2)*z-(1/6)*x|+|(1/3)*z-(1/6)*y|)) ↔ 13/5≤K := by
  rw [(three_label_decoy_price_leakage (1/2) (1/3) (1/6) 0 1 3 K
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2]
  norm_num; constructor
  · rintro ⟨_,_,h⟩; linarith
  · intro h; exact ⟨by linarith,by linarith,by linarith⟩

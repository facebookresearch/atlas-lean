/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.SymmetricBridgeAreaProbes
import Mathlib.Tactic

open Real MeasureTheory InformationTheory

-- For noise variance 1/5, sites 2/5 and 3/5 with both weights 1/5 attain 53/1500.
example : let B := fun t : ℝ => (∫ s in (0:ℝ)..t,s*(1-t))+(∫ s in t..1,t*(1-s))
    let t := (2/5:ℝ); let w := (1/5:ℝ)
    1/12+(t*(1-t)+1/5)*(w^2+w^2)+2*t^2*w*w-2*B t*(w+w)=53/1500 := by
  intro B t w
  have z := (((symmetric_bridge_area_probes (1/5) (by norm_num)).2.2 t
    (by constructor <;> norm_num [t])).2 w w).1
  exact z.trans (by norm_num [t,w])

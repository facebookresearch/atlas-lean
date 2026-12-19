/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.ExponentialInspectionMaximin
import Mathlib.Tactic

open Real InformationTheory

-- For rate two or four, achieving the optimal worst-case precision forces
-- the inspection to occur at half log three.
example (t : ℝ) (p : 0<t)
    (best : min ((2*t)^2/(exp (2*t)-1)) ((2*(2*t))^2/(exp (2*(2*t))-1))=(log 3)^2/2) :
    t=log 3/2 := ((exponential_inspection_maximin 2 (by norm_num)).2.2.2.2 t p).2.mp best

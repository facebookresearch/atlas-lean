/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.FallibleLatchHysteresisSplit
import Mathlib.Tactic

open InformationTheory Real MeasureTheory

-- With up reliability 1/4, down reliability one, and price 1/4, a saving of
-- 1/16 requires lower width 1/4 and upper width 1/2.
example (u v : ℝ) (un : 0≤u) (vn : 0≤v) (uv : u+v≤1) :
    let G := ((1*u)*(1/4)*((∫ x in (1-v)..1,2*x-1)-(1/4)*v)+
      ((1/4)*v)*1*((∫ x in (0:ℝ)..u,1-2*x)-(1/4)*u))/((1/4)*v+1*u)
    G=1/16 → u=1/4 ∧ v=1/2 := by
  intro G g
  have h := ((fallible_latch_hysteresis_split (1/4) 1 (1/4) (by norm_num) (by norm_num)
    (by constructor <;> norm_num)).2 u un v vn uv).2
  have z := h.mp (by convert g using 1; norm_num [G])
  norm_num at z; constructor <;> linarith only [z.1,z.2]

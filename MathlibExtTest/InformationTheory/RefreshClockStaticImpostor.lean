/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.RefreshClockStaticImpostor
import Mathlib.Tactic

open InformationTheory Set

-- With quarter/three-quarter emissions and half refresh, the ordinary pair has mass 9/32;
-- the comparable pair with one intervening unscored attempt has only 17/64.
example : ∃ l>0,∃ u∈Ioo l (1:ℝ),∃ w∈Ioo (0:ℝ) 1,
    w*l^2+(1-w)*u^2=9/32 ∧ 17/64<w*l^2+(1-w)*u^2 := by
  obtain ⟨l,lp,u,ui,w,wi,all,strict⟩ := refresh_clock_static_impostor (1/4) (3/4) (1/2) (1/2)
    (by norm_num) (by norm_num) (by norm_num) (by constructor <;> norm_num)
    (by constructor <;> norm_num)
  have e := (all 2).symm
  refine ⟨l,lp,u,ui,w,wi,?_,?_⟩
  · convert e using 1; norm_num [Function.iterate_succ_apply']
  · convert strict using 1; norm_num

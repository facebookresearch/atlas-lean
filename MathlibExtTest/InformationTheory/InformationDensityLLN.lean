/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.InformationTheory.InformationDensityLLN

open InformationTheory

-- For a noiseless channel the supported pair (a,a) conveys the surprisal of a, in bits.
example {α : Type*} [Fintype α] (p : PMF α) (a : α) (ha : a ∈ p.support) :
    0 < ((channelJoint PMF.pure p) (a, a)).toReal ∧
      channelInformationDensity p PMF.pure (a, a) = -Real.logb 2 (p a).toReal := by
  classical
  have h : (channelJoint PMF.pure p).map Prod.snd = p := by
    simp [channelJoint, PMF.map_bind, PMF.pure_map]
  have hpos := (PMF.mem_support_iff p a).mp ha
  constructor
  · simpa [channelJoint_apply, PMF.pure_apply] using
      ENNReal.toReal_pos hpos (p.apply_ne_top a)
  · rw [channelInformationDensity, h]
    simp [PMF.pure_apply, Real.logb_inv]

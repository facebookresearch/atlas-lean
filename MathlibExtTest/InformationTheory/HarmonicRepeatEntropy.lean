/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.HarmonicRepeatEntropy
import Mathlib.Tactic

open Finset Real InformationTheory

-- At two fresh draws after a fair binary reference the mean is 5/8 nat;
-- one more draw adds 1/24 nat. This uses the truncated observation law.
example : let p := fun _ : Bool => (1/2:ℝ)
    let H := fun m : ℕ => ∑ j ∈ range m,1/((j:ℝ)+1)
    let E := fun k : ℕ => ∑ i,p i*((∑ j ∈ range k,p i*(1-p i)^j*H j)+(1-p i)^k*H k)
    E 2=5/8 ∧ E 3-E 2=1/24 := by
  intro p H E
  have h := harmonic_repeat_entropy p (by intros; norm_num [p]) (by norm_num [p,Fintype.sum_bool]) 2
  have v := h.1; have step := h.2.2.2
  change E 2=_ at v; change E 3-E 2=_ at step
  exact ⟨by rw [v]; norm_num [p,Fintype.sum_bool,sum_range_succ],
    by rw [step]; norm_num [p,Fintype.sum_bool]⟩

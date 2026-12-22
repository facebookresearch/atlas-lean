/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.InspectionBinIncidenceFibers
import Mathlib.Tactic

open InformationTheory MeasureTheory Set

-- At unit slope cap, bin-hit rates 1/8 and 7/8 pin the midpoint mass to one half.
example (z : ℝ) (zi : z∈Ioo (0:ℝ) 1) :
    let shape := fun m (F : ℝ → ℝ) => Continuous F ∧ F 0=0 ∧ F 1=m ∧
      ∀ s t : ℝ,s≤t → 0≤F t-F s ∧ F t-F s≤1*(t-s)
    let J := fun F : ℝ → ℝ => ∫ t in (0:ℝ)..1,F t
    (∃ F G,shape z F ∧ shape (1-z) G ∧ J F=1/8 ∧ z+J G=7/8) ↔ z=1/2 := by
  intro shape J
  apply (inspection_bin_incidence_fibers 1 z (1/8) (7/8) zero_lt_one zi
    (max_lt zi.2 (by linarith only [zi.1]))).trans
  constructor
  · rintro ⟨⟨l,_⟩,⟨_,u⟩⟩
    nlinarith only [l,u,sq_nonneg (z-1/2)]
  · rintro rfl; norm_num

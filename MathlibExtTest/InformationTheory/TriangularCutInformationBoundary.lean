/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.TriangularCutInformationBoundary
import Mathlib.Tactic

open Set InformationTheory

-- Moving the pair halfway closer to the support edge and balancing
-- its allocation strictly improves every interior design at the old pair.
example (t w : ℝ) (p : t∈Ioo (0:ℝ) 1) :
    let q := fun z : ℝ => (1-z)^2/2; let J := fun z => (1-z)^2/(q z*(1-q z))
    let det := fun z s : ℝ => J z*(z^2*J z)-((2*s-1)*z*J z)^2
    det t w<det ((t+1)/2) (1/2) := by
  intro q J det; have h := triangular_cut_information_boundary
  have best := ((h.1 t p).2.2.2.2 w).1
  have next : (t+1)/2∈Ioo (0:ℝ) 1 := ⟨by linarith only [p.1],by linarith only [p.2]⟩
  exact best.trans_lt (h.2.1 p next (by linarith only [p.2]))

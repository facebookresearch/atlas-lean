/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.CWComplex.CWFamilyConnectivity
import Mathlib.Tactic

noncomputable section
open Set TopCat DiskFamily Topology

-- Vanishing only in the dimension range also forces *every* map out of X to be freely
-- nullhomotopic, with no connectivity hypothesis at all on its target.
example {X Y : TopCat.{0}} (c : TopCat.CWComplex X) (n : ℕ) (dim : ∀ γ : c.Cells, γ.j ≤ n)
    [PathConnectedSpace X] (x₀ : X) (πzero : ∀ k, 0 < k → k ≤ n → Subsingleton (π_ k X x₀))
    (f : C(X, Y)) : f.Nullhomotopic := by
  have : ContractibleSpace X := DiskFamily.contractible c n dim x₀ πzero
  obtain ⟨x, H⟩ := id_nullhomotopic X
  exact ⟨f x, by simpa using (ContinuousMap.Homotopic.refl f).comp H⟩

end

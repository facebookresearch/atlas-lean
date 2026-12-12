/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.SystemsBiology.SkeletalRootGhost

open Set RootSystemMeasure
open scoped NNReal

-- An inactive limb imposes no Lipschitz cost in the bound.
example {g : Fin 2 → ℝ → ℝ} (D : Fin 2 → Set ℝ) (K : Fin 2 → ℝ≥0)
    (hg : ∀ i, LipschitzOnWith (K i) (g i) (D i)) :
    LipschitzOnWith (K 0) (g 0) (⋂ i, D i) := by
  simpa [Fin.sum_univ_two] using lipschitzOnWith_ghostCurve (fun i : Fin 2 ↦ if i = 0 then 1 else 0)
    K D g hg

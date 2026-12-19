/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import MathlibExt.Topology.VectorBundle.MobiusLineSections
import Mathlib.Tactic

noncomputable section
open MobiusLine Complex Topology

-- Pulling back a chosen root along any continuous map yields a product without hypotheses on Y.
example {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] (a : C(X, Circle)) (g : C(Y, X))
    (s : C(X, Circle)) (h : ∀ x, s x ^ 2 = a x) :
    ∃ e : {p : Y × ℂ // p.2 ∈ line (a (g p.1))} ≃ₜ Y × ℝ, ∀ p, (e p).1 = p.val.1 :=
  (product_iff_root (a.comp g)).mpr ⟨s.comp g, fun y ↦ h (g y)⟩

end

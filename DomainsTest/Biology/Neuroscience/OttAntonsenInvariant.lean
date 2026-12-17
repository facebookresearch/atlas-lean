/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.OttAntonsenInvariant

/-!
# Tests for invariance of the Ott–Antonsen Lorentzian manifold
-/

namespace DomainsTest.Biology.Neuroscience.OttAntonsenInvariant

open WantedExt.Biology.Neuroscience.OttAntonsenWanted
open MeasureTheory Filter Set Topology

private theorem zero_admissible : Admissible (fun _ : ℂ => 0) := by
  refine ⟨fun _ _ => by simp, continuousOn_const, differentiableOn_const _,
    fun _ => by simp, tendsto_const_nhds⟩

-- The zero family is supplied independently, not obtained by choosing the existential witness.
-- Its Cauchy integral gives zero order parameter at every nonnegative time, including zero.
example (Ω ω₀ : ℝ) : ∃ r : ℝ → ℂ, (∀ t ≥ 0, r t = 0) ∧
    ∀ t ≥ 0, HasDerivWithinAt r (orderField 0 0 Ω ω₀ (r t)) (Ici 0) t := by
  obtain ⟨r, _, hrd, _, hall⟩ :=
    exists_order_parameter_invariant 0 0 Ω ω₀ (fun _ => 0) zero_admissible
  let α : ℂ → ℝ → ℂ := fun _ _ => 0
  have hα (w : ℂ) (_hw : w.im ≤ 0) : α w 0 = 0 ∧ ∀ t ≥ 0,
      HasDerivWithinAt (α w) (ansatzField Ω w (0 * r t + 0) (α w t)) (Ici 0) t := by
    refine ⟨rfl, fun t _ => ?_⟩
    simpa [α, ansatzField] using
      (hasDerivWithinAt_const (x := t) (s := Ici 0) (c := (0 : ℂ)))
  refine ⟨r, fun t ht => ?_, hrd⟩
  have h := (hall α hα t ht).2
  apply (starRingEnd ℂ).injective
  simpa [α] using h

end DomainsTest.Biology.Neuroscience.OttAntonsenInvariant

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.CancerGenomics.LactateDamageCompactness

/-! # Regression tests for lactate–damage compactness witnesses -/

open MeasureTheory Set Filter
open scoped ENNReal Topology
open Domains.Biology.CancerGenomics.LactateDamageControl
open MathlibExt.MeasureTheory (WeakL2Convergence)
open MathlibExt.Analysis.PDE.CylinderSobolev (cylinder)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

namespace DomainsTest.Biology.CancerGenomics.LactateDamageCompactness

variable {d : ℕ} {P : Model d}

/-- The time-integrated lactate equation's `L²` slices have finite dual norm, including at
both endpoints. This assertion uses the actual weak solution, not a second state model. -/
theorem lactateSlice_dualNorm_finite {χ : ControlProfiles d} {s : State d}
    (hs : P.IsWeakSolution χ s) {t : ℝ} (ht : t ∈ Icc 0 P.T) :
    P.dom.lactateDualNorm (s.σ t) < ⊤ :=
  (P.dom.lactateDualNorm_le_l2 (hs.σ_slice t ht)).trans_lt (hs.σ_slice t ht).eLpNorm_lt_top

/-- The norm does not report a finite value on data outside the density space. -/
theorem dualNorm_nonL2_is_top (f : E d → ℝ) (hf : ¬ MemLp f 2 (volume.restrict P.dom.carrier)) :
    P.dom.lactateDualNorm f = ⊤ := by
  classical
  rw [C2Domain.lactateDualNorm, ite_eq_right hf]

/-- A weak terminal lactate conclusion also controls fixed spatial `L²` tests after a further
subsequence, without supplying a strong terminal norm. -/
theorem terminalLactate_subsequence {s : ℕ → State d} {s₀ : State d}
    (h : P.CompactStateConvergence s s₀) {r : ℕ → ℕ} (hr : StrictMono r)
    {v : E d → ℝ} (hv : MemLp v 2 (volume.restrict P.dom.carrier)) :
    Tendsto (fun n ↦ ∫ x in P.dom.carrier, (s (r n)).σ P.T x * v x) atTop
      (𝓝 (∫ x in P.dom.carrier, s₀.σ P.T x * v x)) :=
  (h.lactate_terminal.subsequence hr).pairing v hv

/-- The sign premise at the admissible lower threshold transfers to the actual lactate
control, which is the sign needed in the weak equation. -/
theorem admissibleLactate_sign {Ad : AdmissibleData d} {χ : ControlProfiles d}
    (hχ : χ ∈ Ad.admissible P)
    (hlo : ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ Ad.lo₂ y.1 y.2) :
    ∀ᵐ y ∂volume.restrict (cylinder P.T P.dom.carrier), 0 ≤ χ.2 y.1 y.2 :=
  AdmissibleData.nonneg_lactateControl hχ hlo

end DomainsTest.Biology.CancerGenomics.LactateDamageCompactness

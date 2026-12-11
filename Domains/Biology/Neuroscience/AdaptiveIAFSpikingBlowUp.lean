/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Analysis.ODE.MonotoneTrajectory
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import MathlibExt.Analysis.Calculus.DerivSignNearPoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The spiking zone of an adaptive integrate-and-fire neuron

We use the positive tail of `F(x) - b x + I₀` to describe the strict voltage threshold, including
the case of no root. The continuous-time results below only use the current bound on the time
interval in question. Inverse-time derivatives are relative to the voltages actually attained.
-/

@[expose] public section

open Set Filter Topology

namespace AdaptiveIAF

/-- The spiking zone for a nonlinearity `F`, coupling `b` and lower input level `I₀` comprises the
states `(v,w)` with `w ≤ b v` and `F(x) - b x + I₀ > 0` at **every** voltage `x ≥ v`.
For a continuous nonlinearity with positive tail this excludes the rightmost nullcline root itself.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Definition 1 and the strict voltage inequality in the proof of Theorem 5(ii). -/
def InSpikingZone (F : ℝ → ℝ) (b I₀ v w : ℝ) : Prop :=
  w ≤ b * v ∧ ∀ x, v ≤ x → 0 < F x - b * x + I₀

/-- Suppose `F` is continuous and `F(x) - b x + I₀` is eventually positive at infinity.
Then `(v,w)` is in the spiking zone precisely when `w ≤ b v` and every real root of
`F(r) - b r + I₀ = 0` is strictly below `v`. With no roots the latter condition is vacuous.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Definition 1 and Theorem 5(ii); the root-free formulation is derived here. -/
theorem inSpikingZone_iff_roots_lt {F : ℝ → ℝ} {b I₀ v w : ℝ} (hF : Continuous F)
    (hpos : ∀ᶠ x in atTop, 0 < F x - b * x + I₀) :
    InSpikingZone F b I₀ v w ↔ w ≤ b * v ∧ ∀ r, F r - b * r + I₀ = 0 → r < v := by
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · intro h r hr
    by_contra! hvr
    exact (h r hvr).ne' hr
  · intro h x hx
    by_contra! hn
    obtain ⟨y, hxy, hy⟩ := ((eventually_ge_atTop x).and hpos).exists
    have hc : Continuous (fun z ↦ F z - b * z + I₀) := by fun_prop
    obtain ⟨z, hz, he⟩ := intermediate_value_Icc hxy hc.continuousOn (show
      (0 : ℝ) ∈ Icc (F x - b * x + I₀) (F y - b * y + I₀) from ⟨hn, hy.le⟩)
    exact (not_lt_of_ge (hx.trans hz.1)) (h z he)

private theorem gap_nonneg {v w F I : ℝ → ℝ} {a b s t : ℝ} (hst : s ≤ t) (hb : 0 ≤ b)
    (h0 : w s ≤ b * v s) (hG : ∀ x ∈ Icc s t, 0 ≤ F (v x) - b * v x + I x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Icc s t, HasDerivAt w (a * (b * v x - w x)) x) : w t ≤ b * v t := by
  let H (x : ℝ) := Real.exp ((a - b) * x) * (b * v x - w x)
  have hd (x : ℝ) (hx : x ∈ Icc s t) : HasDerivAt H
      (Real.exp ((a - b) * x) * (b * (F (v x) - b * v x + I x))) x := by
    have he := ((hasDerivAt_id x).const_mul (a - b)).exp
    exact (he.mul (((hv x hx).const_mul b).sub (hw x hx))).congr_deriv (by dsimp; ring)
  have hm : MonotoneOn H (Icc s t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc s t)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt)
    · exact fun x hx ↦ (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [(hd x (interior_subset hx)).deriv]
      exact mul_nonneg (Real.exp_pos _).le (mul_nonneg hb (hG x (interior_subset hx)))
  have hHt := (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr h0)).trans
    (hm (left_mem_Icc.mpr hst) (right_mem_Icc.mpr hst) hst)
  exact sub_nonneg.mp ((mul_nonneg_iff_of_pos_left (Real.exp_pos _)).mp hHt)

/-- On `[s,t]` let `v' = F(v) - w + I` and `w' = a(bv - w)`. If `b ≥ 0`, `I ≥ I₀` throughout
this interval and the initial state belongs to the spiking zone, all its states stay in the zone,
voltage is strictly increasing, and its velocity is strictly positive. This needs no sign on `a`.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, Theorem 2(i,ii) and Appendix A, Theorem 5. -/
theorem spikingZone_invariant {v w F I : ℝ → ℝ} {a b I₀ s t : ℝ} (hb : 0 ≤ b)
    (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ x ∈ Icc s t, I₀ ≤ I x)
    (hv : ∀ x ∈ Icc s t, HasDerivAt v (F (v x) - w x + I x) x)
    (hw : ∀ x ∈ Icc s t, HasDerivAt w (a * (b * v x - w x)) x) :
    (∀ x ∈ Icc s t, InSpikingZone F b I₀ (v x) (w x) ∧ 0 < F (v x) - w x + I x) ∧
      StrictMonoOn v (Icc s t) := by
  have hc : ContinuousOn v (Icc s t) := fun x hx ↦ (hv x hx).continuousAt.continuousWithinAt
  let S := {x | v s ≤ v x}
  have hclosed : IsClosed (S ∩ Icc s t) := by
    rw [inter_comm]
    exact hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Ici
  have hgap (x : ℝ) (hx : x ∈ Icc s t) (hall : Icc s x ⊆ S) : w x ≤ b * v x := by
    have hs : Icc s x ⊆ Icc s t := Icc_subset_Icc_right hx.2
    refine gap_nonneg hx.1 hb h0.1 (fun z hz ↦ ?_) (fun z hz ↦ hv z (hs hz))
      (fun z hz ↦ hw z (hs hz))
    linarith [h0.2 (v z) (hall hz), hI z (hs hz)]
  have hS : Icc s t ⊆ S := by
    apply hclosed.Icc_subset_of_forall_mem_nhdsGT_of_Icc_subset (show s ∈ S from le_rfl)
    intro x hx hall
    have hstart : v s ≤ v x := hall (right_mem_Icc.mpr hx.1)
    have hx' := Ico_subset_Icc_self hx
    have hp : 0 < F (v x) - w x + I x := by
      linarith [hgap x hx' hall, h0.2 (v x) hstart, hI x hx']
    exact (MathlibExt.Analysis.Calculus.eventually_lt_of_hasDerivAt_pos (hv x hx') hp).1.mono
      fun y hy ↦ hstart.trans hy.le
  have hzone (x : ℝ) (hx : x ∈ Icc s t) : InSpikingZone F b I₀ (v x) (w x) ∧
      0 < F (v x) - w x + I x := by
    have hle := hgap x hx ((Icc_subset_Icc_right hx.2).trans hS)
    exact ⟨⟨hle, fun y hy ↦ h0.2 y ((hS hx).trans hy)⟩,
      by linarith [h0.2 (v x) (hS hx), hI x hx]⟩
  exact ⟨hzone, strictMonoOn_of_deriv_pos (convex_Icc s t) hc fun x hx ↦ by
    rw [(hv x (interior_subset hx)).deriv]; exact (hzone x (interior_subset hx)).2⟩

/-- Under the same interval ODEs, initial spiking-zone condition, `b ≥ 0` and current lower bound
`I ≥ I₀` on `[s,t]`, let `T` invert `v` on that interval. At each attained voltage `v x`, the
derivatives of `T` and `w ∘ T` within the voltage image are `1/(F(v x)-w x+I x)` and
`a(b v x-w x)/(F(v x)-w x+I x)`. The interval need not contain a spike.

Sources: J. Touboul, *On the Simulation of Nonlinear Bidimensional Spiking Neuron Models*,
arXiv:1008.1954, §3, equation (6), Theorem 2(ii). -/
theorem voltage_derivatives {v w F I : ℝ → ℝ} {a b I₀ s t x : ℝ} (hb : 0 ≤ b)
    (h0 : InSpikingZone F b I₀ (v s) (w s)) (hI : ∀ u ∈ Icc s t, I₀ ≤ I u)
    (hv : ∀ u ∈ Icc s t, HasDerivAt v (F (v u) - w u + I u) u)
    (hw : ∀ u ∈ Icc s t, HasDerivAt w (a * (b * v u - w u)) u) (hx : x ∈ Icc s t) :
    let T := Function.invFunOn v (Icc s t)
    let J := v '' Icc s t
    HasDerivWithinAt T (1 / (F (v x) - w x + I x)) J (v x) ∧
      HasDerivWithinAt (w ∘ T) (a * (b * v x - w x) / (F (v x) - w x + I x)) J (v x) := by
  have h := spikingZone_invariant hb h0 hI hv hw
  exact MathlibExt.Analysis.ODE.hasDerivWithinAt_reparametrize hx
    (fun u hu ↦ (hv u hu).continuousAt.continuousWithinAt) h.2
    (hv x hx).hasDerivWithinAt (hw x hx).hasDerivWithinAt (h.1 x hx).2.ne'

end AdaptiveIAF

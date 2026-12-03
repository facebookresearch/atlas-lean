/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Probability.Process.ContinuousTimeMarkovChain.PathIntegral
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Transport of finite-state path integrals

The transition law is specified *before* introducing velocities, by conditioning on the
first jump. The survival factor in state `i` is the exponential of the integral of `Qᵢᵢ`;
survival up to `r` times `Qᵢₗ(r) dr` is the law of a first jump to `l ≠ i`. The same law
works for absorbing states, and at a state of zero initial mass it requires no division by
that mass. Neither a forward equation nor a derivative of the joint CDF is process data.

Source: A. Miroshnikov and M. Steinrücken, arXiv:1609.08880, Appendix A, (A1)–(A2),
Proposition A.5 and the holding-time law (A.12). The independent right initial trace is
`tendsto_jointCDF_zero` (Proposition A.8).
-/

@[expose] public section

open MeasureTheory Set Filter Topology Matrix
open scoped NNReal ENNReal

namespace ProbabilityTheory.FiniteStatePath

/-- **Transport–forward system (Miroshnikov–Steinrücken, Proposition A.5).** On an open
positive-time region where the vector of joint CDFs is Lipschitz, at Lebesgue-almost every
point each component has a total derivative. Its time partial plus its spatial partials
weighted by the velocity of the *destination* state equals the incoming row-vector flow.
Openness is relative to the nonnegative time half-space. The time-zero slice is Lebesgue-null;
its right trace is a separate result. -/
theorem_wanted jointCDF_transport {Ω : Type*} [MeasurableSpace Ω] {n d : ℕ} [NeZero n]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {X : ℝ≥0 → Ω → Fin n}
    {Q : ℝ≥0 → Matrix (Fin n) (Fin n) ℝ} (hX : IsJumpChain μ X Q)
    (v : Fin n → Fin d → ℝ) {U : Set (ℝ × (Fin d → ℝ))}
    (hU : ∃ O : Set (ℝ × (Fin d → ℝ)), IsOpen O ∧ U = O ∩ {z | 0 ≤ z.1})
    {K : ℝ≥0} (hLip : LipschitzOnWith K (jointCDF μ X v) U) :
    ∀ᵐ z ∂volume.restrict U, ∀ k, ∃ D : (ℝ × (Fin d → ℝ)) →L[ℝ] ℝ,
      HasFDerivAt (fun y ↦ jointCDF μ X v y k) D z ∧
      D (1, 0) + ∑ j, v k j * D (0, Pi.single j 1) =
        ∑ i, jointCDF μ X v z i * Q z.1.toNNReal i k

end ProbabilityTheory.FiniteStatePath

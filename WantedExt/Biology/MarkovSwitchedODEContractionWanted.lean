/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.PopulationDynamics.MarkovSwitchedODEContraction
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import MathlibExt.LinearAlgebra.Matrix.Irreducible

/-! # An invariant law for a population flow in a finite Markov environment -/

@[expose] public section

open Filter Topology MeasureTheory ProbabilityTheory MarkovSwitchedODE
open scoped InnerProductSpace Matrix NNReal ContDiff

namespace MarkovSwitchedODE

/-- On Euclidean `d`-space let `Vᵢ` be smooth vector fields indexed by finitely many
states. Let `Q` have nonnegative off-diagonal entries, zero row sums and strongly connected
off-diagonal support. Let `ν` be nonnegative, of sum one, with `ν Q = 0`. Suppose that
for all `i,u,v`, `⟪u-v,Vᵢ(u)-Vᵢ(v)⟫ ≤ -ρᵢ ‖u-v‖²` and `∑ᵢ ρᵢ νᵢ > 0`.
For every initial pair `z`, the position paths start at `z.1` and almost surely solve the
switched equation continuously with right derivatives under the canonical chain started
at `z.2`. They are measurable in the noise at each observation time. The Markov kernels
`Kₜ(z)` are their joint position/environment laws. Then exactly one probability measure is
invariant under every `Kₜ`, and from each initial pair these joint laws converge weakly to it.

Sources: Cloez, Dessalles, Genadot, Malrieu, Marguet and Yvinec, *Probabilistic and Piecewise
Deterministic Models in Biology*, ESAIM Proc. Surveys 60 (2017), 225–245,
arXiv:1706.09163v1, §1.3, Theorem 1.4 and (1.1), (1.5). -/
theorem_wanted unique_invariantLaw_of_average_contraction
    {d n : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (hQ : IsRateMatrix Q)
    (hirr : MetaMathlibExt.Matrix.IsSupportIrreducible Q) (ν ρ : Fin n → ℝ)
    (hν : ∀ i, 0 ≤ ν i) (hsum : ∑ i, ν i = 1) (hstat : ν ᵥ* Q = 0)
    (V : Fin n → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hsmooth : ∀ i, ContDiff ℝ ∞ (V i))
    (hcontract : ∀ i u v, ⟪u - v, V i u - V i v⟫_ℝ ≤ -ρ i * ‖u - v‖ ^ 2)
    (haverage : 0 < ∑ i, ρ i * ν i)
    (X : EuclideanSpace ℝ (Fin d) × Fin n → (ℕ → (Fin n → Fin n) × ℝ) → ℝ →
      EuclideanSpace ℝ (Fin d))
    (hm : ∀ z (t : ℝ≥0), Measurable fun ξ => X z ξ t)
    (hX : ∀ z, ∀ᵐ ξ ∂ctmcInputMeasure hQ,
      IsTrajectory V (fun s => ctmcPath Q z.2 ξ s.toNNReal) z.1 (X z ξ))
    (K : ℝ≥0 → Kernel (EuclideanSpace ℝ (Fin d) × Fin n) (EuclideanSpace ℝ (Fin d) × Fin n))
    [∀ t, IsMarkovKernel (K t)]
    (hK : ∀ t z, K t z = (ctmcInputMeasure hQ).map (fun ξ => (X z ξ t, ctmcPath Q z.2 ξ t))) :
    ∃ π : ProbabilityMeasure (EuclideanSpace ℝ (Fin d) × Fin n),
      (∀ t, (K t) ∘ₘ (π : Measure _) = π) ∧
      (∀ μ : ProbabilityMeasure _, (∀ t, (K t) ∘ₘ (μ : Measure _) = μ) → μ = π) ∧
      ∀ z (f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d) × Fin n) ℝ),
        Tendsto (fun t => ∫ w, f w ∂K t z) atTop (𝓝 (∫ w, f w ∂(π : Measure _)))

end MarkovSwitchedODE

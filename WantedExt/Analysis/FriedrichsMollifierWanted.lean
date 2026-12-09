/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.HausdorffDistance
public import Mathlib.Topology.Order
public import MathlibExt.Analysis.PDE.PoissonDirichlet

/-!
# Standard Friedrichs mollifier on Euclidean space

For n ≥ 1, the standard Friedrichs mollifier is a compactly supported smooth
radial kernel whose rescalings form a smooth approximate identity on ℝⁿ.
-/

@[expose] public noncomputable section

namespace MathlibExt.Analysis.FriedrichsMollifierWanted

open MeasureTheory Filter Topology
open MathlibExt.Analysis.PDE.EllipticRegularityWanted (IsTestFunctionOn)
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- The rescaled kernel η_ε, defined by η_ε x = (ε ^ n)⁻¹ * η (ε⁻¹ • x). -/
def mollifierRescaled {n : ℕ} (η : E n → ℝ) (ε : ℝ) : E n → ℝ :=
  fun x => (ε ^ n)⁻¹ * η (ε⁻¹ • x)

/-- The shrunk domain U_ε = {x ∈ U : dist (x, ∂U) > ε}, with U_ε = ℝⁿ when U = ℝⁿ. -/
def mollifierDomain {n : ℕ} (U : Set (E n)) (ε : ℝ) : Set (E n) :=
  { x | x ∈ U ∧ (U = Set.univ ∨ ε < Metric.infDist x (frontier U)) }

/-- The ε-mollification u_ε of u on U_ε, u_ε x = ∫ y in U, η_ε (x - y) * u y. -/
def mollification {n : ℕ} (η u : E n → ℝ) (U : Set (E n)) (ε : ℝ) :
    ↥(mollifierDomain U ε) → ℝ :=
  fun x => ∫ y in U, mollifierRescaled η ε (↑x - y) * u y ∂volume

/-- **Standard Friedrichs mollifier on Euclidean space.** For n ≥ 1, the standard
Friedrichs mollifier is a compactly supported smooth radial kernel whose rescalings
form a smooth approximate identity on ℝⁿ.

Define η ∈ C_c^∞(ℝⁿ) by η x = C * exp (-1 / (1 - ‖x‖ ^ 2)) when ‖x‖ < 1 and
η x = 0 when ‖x‖ ≥ 1, where C > 0 is chosen so that the integral of η over ℝⁿ
equals 1. For each ε > 0, the rescaled kernel η_ε x = (ε ^ n)⁻¹ * η (ε⁻¹ • x) is
nonnegative, supported in the closed ball B̄(0, ε), and has integral 1 over ℝⁿ;
each rescaled kernel is itself a test function, and as ε tends to 0 from above
the mollification of a continuous function on ℝⁿ converges pointwise to it.

Given an open set U ⊆ ℝⁿ, set U_ε = {x ∈ U : dist (x, ∂U) > ε} (with U_ε = ℝⁿ
when U = ℝⁿ). For any u ∈ L¹_loc(U), its ε-mollification u_ε : U_ε → ℝ is
u_ε x = ∫ y in U, η_ε (x - y) * u y = ∫ y in B(0, ε), η_ε y * u (x - y).

The bundled subtype records the base kernel together with all of these
properties: the test-function membership of η, the exponential formula, the
normalization, the rescaled-kernel properties for ε > 0, the approximate-identity
limit, and the mollification identity.

Sources: [L. C. Evans, _Partial Differential Equations_, 2nd ed., AMS,
2010](https://doi.org/10.1090/gsm/019), Appendix C.5, pp. 713–714; [H. Brezis,
_Functional Analysis, Sobolev Spaces and Partial Differential Equations_,
Springer, 2011](https://doi.org/10.1007/978-0-387-70914-7), Section 4.4,
pp. 108–110. -/
public def_wanted friedrichsMollifier (n : ℕ) (hn : 0 < n) :
    { η : E n → ℝ //
      IsTestFunctionOn Set.univ η ∧
      (∃ C : ℝ, 0 < C ∧
        (∀ x : E n, ‖x‖ < 1 → η x = C * Real.exp (-1 / (1 - ‖x‖ ^ 2))) ∧
        (∀ x : E n, 1 ≤ ‖x‖ → η x = 0) ∧
        ∫ x, η x ∂volume = 1) ∧
      (∀ ε : ℝ, 0 < ε →
        IsTestFunctionOn Set.univ (mollifierRescaled η ε) ∧
        (∀ x : E n, 0 ≤ mollifierRescaled η ε x) ∧
        tsupport (mollifierRescaled η ε) ⊆ Metric.closedBall (0 : E n) ε ∧
        ∫ x, mollifierRescaled η ε x ∂volume = 1) ∧
      (∀ u : E n → ℝ, ∀ x : E n, Continuous u →
        Tendsto (fun ε : ℝ => mollification η u Set.univ ε ⟨x, Set.mem_univ x, Or.inl rfl⟩)
          (𝓝[>] 0) (𝓝 (u x))) ∧
      (∀ U : Set (E n), ∀ u : E n → ℝ, IsOpen U → LocallyIntegrableOn u U →
        ∀ ε : ℝ, 0 < ε → ∀ x : ↥(mollifierDomain U ε),
          mollification η u U ε x =
            ∫ y in Metric.ball (0 : E n) ε,
              mollifierRescaled η ε y * u (↑x - y) ∂volume) }

end MathlibExt.Analysis.FriedrichsMollifierWanted

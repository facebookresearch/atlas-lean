/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet
public import MathlibExt.Analysis.Domain.BoundedLipschitzDomain
public import Mathlib.Topology.Connected.Basic

/-!
# Weak solvability of the isotropic conductivity Dirichlet problem

For a bounded strictly positive conductivity `γ ∈ L∞(Ω)` on a bounded Lipschitz
domain `Ω ⊆ ℝᵈ`, the elliptic Dirichlet problem `∇·(γ∇u) = 0` with boundary voltage
`f ∈ H^{1/2}(∂Ω)` has a unique weak solution `u ∈ H¹(Ω)` depending continuously on `f`.

## References

* G. Uhlmann, *Electrical impedance tomography and Calderón's problem*, Inverse
  Problems 25(12) (2009), 123011, https://doi.org/10.1088/0266-5611/25/12/123011:
  Section 2.
* A. Kirsch, *An Introduction to the Mathematical Theory of Inverse Problems*,
  3rd ed., Springer, 2021, https://doi.org/10.1007/978-3-030-63343-1: Chapter 6.
-/

@[expose] public section

namespace MathlibExt.Analysis.IsotropicConductivityDirichletWanted

open MeasureTheory Filter Topology
open scoped ContDiff ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open MathlibExt.Analysis.PDE.EllipticRegularityWanted
open MathlibExt.Analysis.Domain.BoundedLipschitzDomain

/-- **Weak solvability of the isotropic conductivity Dirichlet problem.** Let `d ≥ 2`, let
`Ω ⊆ ℝᵈ` be a bounded Lipschitz domain (`IsBoundedLipschitzDomain`) that is nonempty and
connected (`IsConnected`), and let `γ ∈ L∞(Ω)` satisfy `0 < γmin ≤ γ ≤ γmax` almost
everywhere on `Ω`. Given any boundary voltage `f ∈ H^{1/2}(∂Ω)` with a bounded
right-inverse trace extension `F ∈ H¹(Ω)` satisfying `‖F‖_{H¹} ≤ Ctr ‖f‖_{H^{1/2}}`,
there is a unique weak solution `u ∈ H¹(Ω)` of `∇·(γ∇u) = 0` with `u - F ∈ H₀¹(Ω)`.
The solution is independent of the choice of `F`, uniquely minimizes the Dirichlet
energy `∫ γ|∇v|²` over the Dirichlet class, and satisfies
`‖u‖_{H¹} ≤ C(Ω, γmin, γmax) ‖f‖_{H^{1/2}}`.

This is the Dirichlet theory of Section 2 of G. Uhlmann, *Electrical impedance
tomography and Calderón's problem*, Inverse Problems 25(12) (2009), 123011, and of
Chapter 6 of A. Kirsch, *An Introduction to the Mathematical Theory of Inverse
Problems*, 3rd ed., Springer (2021). The boundary potential `f` is represented by its
extension `F` together with its `H^{1/2}` norm `bndNorm`, with `Ctr` the fixed norm of
the trace right-inverse; the Dirichlet class `{v : v|∂Ω = f}` is
`{v ∈ H¹(Ω) : v - F ∈ H₀¹(Ω)}`. The `H¹` norm is the `L²` sum `‖u‖ + ∑ᵢ ‖∂ᵢu‖` in
`ℝ≥0∞`, as in `interior_H2_regularity`. The constant `C` is chosen before the
conductivity `γ` and the boundary data `F`, hence is uniform over conductivities with
the same bounds and over `f`, and depends only on `Ω`, `γmin`, `γmax` and `Ctr`, as in
the source. Uniqueness and extension-independence hold almost everywhere on `Ω`,
as in `existsUnique_weakSolution_poisson`. The weak equation is `IsWeakSolutionOn`
with `aⁱʲ = γδⁱʲ` (test functions, dense in `H₀¹(Ω)`). -/
theorem_wanted existsUnique_weakSolution_isotropicConductivity {n : ℕ} (hn : 2 ≤ n)
    {Ω : Set (E n)} (hΩ : IsBoundedLipschitzDomain Ω) (hΩ_conn : IsConnected Ω)
    {γmin γmax : ℝ} (hγmin_pos : 0 < γmin)
    {Ctr : ℝ} (hCtr_nonneg : 0 ≤ Ctr) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ γ : E n → ℝ, MemLp γ ∞ (volume.restrict Ω) →
      (∀ᵐ x ∂(volume.restrict Ω), γmin ≤ γ x ∧ γ x ≤ γmax) →
      ∀ F : E n → ℝ, MemH1On Ω F →
      ∀ bndNorm : ℝ, 0 ≤ bndNorm →
      (∃ DF : Fin n → E n → ℝ,
        (∀ i, MemLp (DF i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i F (DF i)) ∧
        eLpNorm F 2 (volume.restrict Ω) + ∑ i, eLpNorm (DF i) 2 (volume.restrict Ω) ≤
          ENNReal.ofReal Ctr * ENNReal.ofReal bndNorm) →
      ∃ u : E n → ℝ, MemH1On Ω u ∧ MemH10On Ω (u - F) ∧
        IsWeakSolutionOn Ω (fun i j x => if i = j then γ x else 0) 0 0 0 u ∧
        (∃ Du : Fin n → E n → ℝ,
          (∀ i, MemLp (Du i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i u (Du i)) ∧
          (∀ v : E n → ℝ, ∀ Dv : Fin n → E n → ℝ, MemH1On Ω v → MemH10On Ω (v - F) →
            (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) →
            ∫ x in Ω, γ x * (∑ i, Du i x ^ 2) ≤ ∫ x in Ω, γ x * (∑ i, Dv i x ^ 2)) ∧
          (∀ v : E n → ℝ, ∀ Dv : Fin n → E n → ℝ, MemH1On Ω v → MemH10On Ω (v - F) →
            (∀ i, MemLp (Dv i) 2 (volume.restrict Ω) ∧ IsWeakPartialDerivOn Ω i v (Dv i)) →
            ∫ x in Ω, γ x * (∑ i, Dv i x ^ 2) = ∫ x in Ω, γ x * (∑ i, Du i x ^ 2) →
            v =ᵐ[volume.restrict Ω] u) ∧
          eLpNorm u 2 (volume.restrict Ω) + ∑ i, eLpNorm (Du i) 2 (volume.restrict Ω) ≤
            ENNReal.ofReal C * ENNReal.ofReal bndNorm) ∧
        (∀ w : E n → ℝ, MemH1On Ω w → MemH10On Ω (w - F) →
          IsWeakSolutionOn Ω (fun i j x => if i = j then γ x else 0) 0 0 0 w →
          w =ᵐ[volume.restrict Ω] u) ∧
        ∀ F' : E n → ℝ, MemH1On Ω F' → MemH10On Ω (F - F') →
          ∀ u' : E n → ℝ, MemH1On Ω u' → MemH10On Ω (u' - F') →
          IsWeakSolutionOn Ω (fun i j x => if i = j then γ x else 0) 0 0 0 u' →
          u' =ᵐ[volume.restrict Ω] u

end MathlibExt.Analysis.IsotropicConductivityDirichletWanted

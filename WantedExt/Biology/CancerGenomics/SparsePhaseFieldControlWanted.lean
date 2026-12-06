/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.SparsePhaseFieldControl

/-!
# Well-posedness, optimality conditions and quadratic growth for sparse tumour control

Results of Sprekels and Tröltzsch on the sparse optimal control of the viscous
Cahn–Hilliard–reaction–diffusion tumour model with logarithmic potential of
`Domains.Biology.CancerGenomics.SparsePhaseFieldControl`: unique strong solutions with a uniform
separation of the tumour fraction from `±1` (Theorem 2.2), unique weak solutions of the adjoint
system, the first-order necessary condition (Theorem 3.2), full sparsity with the projection
formulas (Theorem 3.4), and the second-order sufficient condition with quadratic growth in
`L²(Q)²` (Theorem 3.6).

## References

* J. Sprekels and F. Tröltzsch, "Second-order sufficient conditions in the sparse optimal control
  of a phase field tumor growth model with logarithmic potential", *ESAIM: Control Optim. Calc.
  Var.* 30 (2024), 13, <https://doi.org/10.1051/cocv/2023084>. Locators follow the preprint
  arXiv:2306.06389v1: Theorem 2.2 with (2.4)–(2.8), the adjoint system (3.1)–(3.13) and the
  existence and uniqueness statement before (3.6) (citing P. Colli, A. Signori and J. Sprekels,
  *ESAIM Control Optim. Calc. Var.* 27 (2021), paper no. 73, Theorem 5.2), and Theorems 3.2, 3.4
  and 3.6.
-/

open MeasureTheory Set
open Domains.Biology.CancerGenomics.SparsePhaseFieldControl
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted

/-- **Existence and uniqueness of strong solutions of the tumour system** (Sprekels and
Tröltzsch, Theorem 2.2). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`),
and let `u` be a control with both components in `L^∞(Q)`. Then the state system has a strong
solution `(μ, φ, σ)` for `u` (`IsStrongSolution`), and any two strong solutions for `u` agree
almost everywhere on `Q` in each component.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, Theorem 2.2 and (2.4)–(2.6). -/
public theorem_wanted strongSolution_existsUnique {S : SystemData} (hS : S.Assumptions)
    {u : Control} (hu : ∀ i, MemLp (Function.uncurry (u i)) ⊤ (spaceTimeMeasure S.Ω S.T)) :
    (∃ μ φ σ, IsStrongSolution S u μ φ σ) ∧
      ∀ μ φ σ μ' φ' σ', IsStrongSolution S u μ φ σ → IsStrongSolution S u μ' φ' σ' →
        Function.uncurry μ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry μ' ∧
          Function.uncurry φ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry φ' ∧
          Function.uncurry σ =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry σ'

/-- **Uniform separation of the tumour fraction from the pure phases** (Sprekels and Tröltzsch,
Theorem 2.2, separation property (2.8)). Let the system data `S` satisfy (A1)–(A5)
(`SystemData.Assumptions`), and let `R : ℝ`. Then there are `rLow, rHigh` with `-1 < rLow` and
`rHigh < 1` such that, for every control `u` whose components are almost everywhere strongly
measurable on `Q` with `|u i| ≤ R` almost everywhere on `Q`, every strong solution
`(μ, φ, σ)` for `u` satisfies `rLow ≤ φ t x ≤ rHigh` for all `t ∈ [0, T]` and `x ∈ Ω̄`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 2, Theorem 2.2, (2.8), and Remark 2.3. -/
public theorem_wanted strongSolution_separated {S : SystemData} (hS : S.Assumptions) (R : ℝ) :
    ∃ rLow rHigh : ℝ, -1 < rLow ∧ rHigh < 1 ∧ ∀ u : Control,
      (∀ i, AEStronglyMeasurable (Function.uncurry (u i)) (spaceTimeMeasure S.Ω S.T) ∧
        ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), |u i z.1 z.2| ≤ R) →
      ∀ μ φ σ, IsStrongSolution S u μ φ σ →
        ∀ t ∈ Icc 0 S.T, ∀ x ∈ closure S.Ω, φ t x ∈ Icc rLow rHigh

/-- **Existence and uniqueness of the adjoint state** (Sprekels and Tröltzsch, Section 3,
statement before (3.6)). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`)
and the cost data `c` satisfy (C1)–(C2) (`CostData.Assumptions`), let `u` be an admissible
control (`IsAdmissible`), and let `(μ, φ, σ)` be a strong solution for `u`. Then the adjoint
system has a weak solution `(p, q, r)` (`IsAdjointSolution`), and any two weak solutions agree
almost everywhere on `Q` in each component.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3, (3.1)–(3.13), citing P. Colli, A. Signori and J. Sprekels, ESAIM
Control Optim. Calc. Var. 27 (2021), paper no. 73, Theorem 5.2. -/
public theorem_wanted adjointSolution_existsUnique {S : SystemData} (hS : S.Assumptions)
    {c : CostData} (hc : c.Assumptions S) {u : Control} (hu : IsAdmissible S u)
    {μ φ σ : ℝ → E 3 → ℝ} (hy : IsStrongSolution S u μ φ σ) :
    (∃ p q r, IsAdjointSolution S c μ φ σ p q r) ∧
      ∀ p q r p' q' r', IsAdjointSolution S c μ φ σ p q r →
        IsAdjointSolution S c μ φ σ p' q' r' →
        Function.uncurry p =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry p' ∧
          Function.uncurry q =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry q' ∧
          Function.uncurry r =ᵐ[spaceTimeMeasure S.Ω S.T] Function.uncurry r'

/-- **First-order necessary condition for sparse tumour control** (Sprekels and Tröltzsch,
Theorem 3.2, for the sparsity functional (3.24)). Let the system data `S` satisfy (A1)–(A5)
(`SystemData.Assumptions`) and the cost data `c` satisfy (C1)–(C2) (`CostData.Assumptions`). Let
`u` be an admissible control (`IsAdmissible`) with strong solution `(μ, φ, σ)`
(`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let `u` be
locally optimal in `L^∞(Q)²` (`IsLocalMinimizer`). Then there is a subgradient `lam` of the
sparsity term at `u` such that the variational inequality (3.20) holds for every admissible
control (`SatisfiesFirstOrder`).

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.1, Theorem 3.2, (3.20), with `g` from (3.24) and `∂g` from
(3.25). -/
public theorem_wanted firstOrder_necessary {S : SystemData} (hS : S.Assumptions)
    {c : CostData} (hc : c.Assumptions S) {u : Control} {μ φ σ p q r : ℝ → E 3 → ℝ}
    (hu : IsAdmissible S u) (hy : IsStrongSolution S u μ φ σ)
    (hadj : IsAdjointSolution S c μ φ σ p q r) (hmin : IsLocalMinimizer S c u φ) :
    ∃ lam : Control, SatisfiesFirstOrder S c u p r lam

/-- **Full sparsity of locally optimal tumour controls** (Sprekels and Tröltzsch, Theorem 3.4).
Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`) with
`uLow i < 0 < uHigh i` for `i = 0, 1`, and the cost data `c` satisfy (C1)–(C2)
(`CostData.Assumptions`). Let `u` be an admissible control (`IsAdmissible`) with strong solution
`(μ, φ, σ)` (`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let
`u` be locally optimal in `L^∞(Q)²` (`IsLocalMinimizer`). Then there is `lam` with
`SatisfiesFirstOrder S c u p r lam` such that, almost everywhere on `Q`, the projection formulas
`u₁ = max u̲₁ (min ū₁ (-(-h p + κ lam₁) / b₃))` and `u₂ = max u̲₂ (min ū₂ (-(r + κ lam₂) / b₃))`
hold, and `u₁ = 0 ↔ |h p| ≤ κ` and `u₂ = 0 ↔ |r| ≤ κ` almost everywhere on `Q`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.2, Theorem 3.4, (3.21)–(3.22) and (3.26)–(3.29). -/
public theorem_wanted fullSparsity {S : SystemData} (hS : S.Assumptions)
    (hlow : ∀ i, S.uLow i < 0) (hhigh : ∀ i, 0 < S.uHigh i)
    {c : CostData} (hc : c.Assumptions S) {u : Control} {μ φ σ p q r : ℝ → E 3 → ℝ}
    (hu : IsAdmissible S u) (hy : IsStrongSolution S u μ φ σ)
    (hadj : IsAdjointSolution S c μ φ σ p q r) (hmin : IsLocalMinimizer S c u φ) :
    ∃ lam : Control, SatisfiesFirstOrder S c u p r lam ∧
      (∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T),
        u 0 z.1 z.2 = max (S.uLow 0) (min (S.uHigh 0)
          (-(-S.h z.1 z.2 * p z.1 z.2 + c.κ * lam 0 z.1 z.2) / c.b₃)) ∧
        u 1 z.1 z.2 = max (S.uLow 1) (min (S.uHigh 1)
          (-(r z.1 z.2 + c.κ * lam 1 z.1 z.2) / c.b₃))) ∧
      (∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), u 0 z.1 z.2 = 0 ↔ |S.h z.1 z.2 * p z.1 z.2| ≤ c.κ) ∧
      ∀ᵐ z ∂(spaceTimeMeasure S.Ω S.T), u 1 z.1 z.2 = 0 ↔ |r z.1 z.2| ≤ c.κ

/-- **Second-order sufficient condition for sparse tumour control** (Sprekels and Tröltzsch,
Theorem 3.6). Let the system data `S` satisfy (A1)–(A5) (`SystemData.Assumptions`) with
`uLow i < 0 < uHigh i` for `i = 0, 1`, and the cost data `c` satisfy (C1)–(C2)
(`CostData.Assumptions`). Let `u` be an admissible control (`IsAdmissible`) with strong solution
`(μ, φ, σ)` (`IsStrongSolution`) and adjoint state `(p, q, r)` (`IsAdjointSolution`), and let
`lam` satisfy the first-order system `SatisfiesFirstOrder S c u p r lam`. Assume the coercivity
condition: for every critical direction `v` (`IsCriticalDirection`) that is not zero almost
everywhere on `Q` and every linearized solution `(η, ξ, θ)` in the direction `v`
(`IsLinearizedSolution`), `secondVariation S c μ φ σ p q r v η ξ θ > 0`. Then there are
`ε > 0` and `τ > 0` such that `cost S c u φ + τ ‖w - u‖²_{L²(Q)²} ≤ cost S c w φ'` for every
admissible `w` with `‖w - u‖²_{L²(Q)²} < ε²` (`controlNormSq`) and every strong solution
`(μ', φ', σ')` for `w`.

Source: J. Sprekels and F. Tröltzsch, ESAIM Control Optim. Calc. Var. 30 (2024) 13,
arXiv:2306.06389v1, Section 3.3, Theorem 3.6, the coercivity condition (3.42) and the growth
condition (3.43). -/
public theorem_wanted quadraticGrowth_of_secondOrder {S : SystemData} (hS : S.Assumptions)
    (hlow : ∀ i, S.uLow i < 0) (hhigh : ∀ i, 0 < S.uHigh i)
    {c : CostData} (hc : c.Assumptions S) {u lam : Control} {μ φ σ p q r : ℝ → E 3 → ℝ}
    (hu : IsAdmissible S u) (hy : IsStrongSolution S u μ φ σ)
    (hadj : IsAdjointSolution S c μ φ σ p q r) (hfirst : SatisfiesFirstOrder S c u p r lam)
    (hcoercive : ∀ v, IsCriticalDirection S c u μ φ σ v →
      ¬ (∀ i, Function.uncurry (v i) =ᵐ[spaceTimeMeasure S.Ω S.T] 0) →
      ∀ η ξ θ, IsLinearizedSolution S μ φ σ v η ξ θ →
        0 < secondVariation S c μ φ σ p q r v η ξ θ) :
    ∃ ε > 0, ∃ τ > 0, ∀ w : Control, IsAdmissible S w → controlNormSq S (w - u) < ε ^ 2 →
      ∀ μ' φ' σ', IsStrongSolution S w μ' φ' σ' →
        cost S c u φ + τ * controlNormSq S (w - u) ≤ cost S c w φ'

end WantedExt.Biology.CancerGenomics.SparsePhaseFieldControlWanted

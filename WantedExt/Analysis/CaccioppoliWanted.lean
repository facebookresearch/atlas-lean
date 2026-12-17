/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Analysis.PDE.PoissonDirichlet

@[expose] public section

namespace MathlibExt.Analysis.PDE.EllipticRegularityWanted

open MeasureTheory
open scoped ENNReal
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)

/-- **Caccioppoli energy inequality.** For each dimension `n` and ellipticity ratio `κ`,
there is `C > 0` such that every weak solution `u ∈ H¹(U)` of `-div(A ∇u) = 0` on an open
set `U ⊆ ℝⁿ`, with measurable, essentially bounded coefficients satisfying
`λ ∑ᵢ ξᵢ² ≤ ∑ᵢⱼ aⁱʲ(x) ξᵢ ξⱼ` and `|aⁱʲ(x)| ≤ Λ` almost everywhere, where
`0 < λ ≤ Λ` and `Λ / λ = κ`, satisfies
`∫_{B_r(x₀)} ∑ᵢ |∂ᵢu|² ≤ C / (R - r)² * ∫_{B_R(x₀)} |u - k|²`
for every `0 < r < R`, every outer ball with compact closure contained in `U`, and every
`k ∈ ℝ`. The derivatives are arbitrary `L²(U)` representatives of the weak partial
derivatives. The coefficient indices in `IsWeakSolutionOn` are transposed so that the flux
has components `∑ⱼ aⁱʲ ∂ⱼu`. The constant is chosen before all data except `n` and `κ`.

Sources: J. Moser, *On Harnack's theorem for elliptic differential equations*, Comm. Pure
Appl. Math. 14 (1961), 577–591, Section 2, pp. 579–581,
https://doi.org/10.1002/cpa.3160140329; D. Gilbarg and N. S. Trudinger, *Elliptic Partial
Differential Equations of Second Order*, Springer, 2001, Section 8.6, proof of Theorem 8.17,
pp. 194–196, https://doi.org/10.1007/978-3-642-61798-0. -/
theorem_wanted caccioppoli_energy_inequality (n : ℕ) (κ : ℝ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (lam Λ : ℝ) (hlam : 0 < lam) (hlam_le : lam ≤ Λ) (hratio : Λ / lam = κ)
        (U : Set (E n)) (hU : IsOpen U) (a : Fin n → Fin n → E n → ℝ)
        (ha : ∀ i j, MemLp (a i j) ∞ (volume.restrict U))
        (hell : ∀ᵐ x ∂volume.restrict U, ∀ ξ : Fin n → ℝ,
          lam * ∑ i, ξ i ^ 2 ≤ ∑ i, ∑ j, a i j x * ξ i * ξ j)
        (hbound : ∀ᵐ x ∂volume.restrict U, ∀ i j, |a i j x| ≤ Λ)
        (u : E n → ℝ) (hu : MemH1On U u)
        (hsol : IsWeakSolutionOn U (fun i j x => a j i x) 0 0 0 u)
        (Du : Fin n → E n → ℝ)
        (hDu : ∀ i, MemLp (Du i) 2 (volume.restrict U) ∧
          IsWeakPartialDerivOn U i u (Du i))
        (x₀ : E n) (r R : ℝ) (hr : 0 < r) (hrR : r < R)
        (hcompact : IsCompact (closure (Metric.ball x₀ R)))
        (hball : closure (Metric.ball x₀ R) ⊆ U) (k : ℝ),
        (∫ x in Metric.ball x₀ r, ∑ i, (Du i x) ^ 2) ≤
          C / (R - r) ^ 2 * ∫ x in Metric.ball x₀ R, (u x - k) ^ 2

end MathlibExt.Analysis.PDE.EllipticRegularityWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Biology.CancerGenomics.MultispeciesCHKS

/-!
# Well-posedness of the multi-species Cahn–Hilliard–Keller–Segel tumour model

Colli, Gilardi, Signori and Sprekels's Theorems 2.2 and 2.3 for the state system of
`Domains.Biology.CancerGenomics.MultispeciesCHKS`: under the structural hypotheses (2.3)–(2.8)
and the hypotheses (2.10)–(2.16) on the control bound and the initial data, the variational
problem (2.22)–(2.27) has a unique solution in the class `𝒴 = 𝒴₁ × 𝒴₂ × 𝒴₃ × 𝒴₄ × 𝒴₄`,
whose `𝒴`-norm and range of the tumour phase are bounded independently of the control, and the
solution depends Lipschitz continuously on the control in the norms of (2.32).

The norm of `𝒴` is taken as the maximum of the norms of the spaces that make up its factors
(`CylField.InY1` to `CylField.InY4`), and the continuous-dependence norms likewise
(`ContDepBound`); other choices of equivalent norms change only the constants `K₁` and `K₂`.

## References

* P. Colli, G. Gilardi, A. Signori, J. Sprekels, *Solvability and optimal control of a
  multi-species Cahn–Hilliard–Keller–Segel tumor growth model*, ESAIM: Control, Optimisation and
  Calculus of Variations 31 (2025), 85, <https://doi.org/10.1051/cocv/2025070>. Numbers refer to
  the preprint, arXiv:2407.18162v1 (2024): Section 2, Theorems 2.2 and 2.3, with the estimates
  (2.30)–(2.32); proofs in Sections 3 and 4.
-/

open MeasureTheory Set
open MathlibExt.Analysis.SobolevMorreyWanted.Analysis.SobolevMorreyProblem (E)
open Domains.Biology.CancerGenomics.MultispeciesCHKS

@[expose] public section

namespace WantedExt.Biology.CancerGenomics.MultispeciesCHKSWanted

/-- **Well-posedness, stability, separation and continuous dependence for the multi-species
Cahn–Hilliard–Keller–Segel tumour model** (Colli, Gilardi, Signori and Sprekels, Theorems 2.2
and 2.3). Assume that:
* the structure `P` is admissible (`Params.IsAdmissible`): `m > 0`, `χ_φ, χ_a ∈ (0, 1)`,
  `h ∈ W^{2,∞}(ℝ)` (`h` is `C¹`, `h` and `h'` are bounded and `h'` is Lipschitz), and
  `F = F₁ + F₂` has domain `D(F)` equal to `ℝ` or `(0, 1)`, with `F₁` and `F₂` of class `C⁴` on
  `D(F)`, `F₁` convex and `F₂'` Lipschitz on `D(F)`; if `D(F) = ℝ` then `F(r)/r² → +∞` as
  `|r| → ∞`, and if `D(F) = (0, 1)` then `F'(r) → -∞` as `r → 0⁺`, `F'(r) → +∞` as `r → 1⁻`
  and `|F₁''(r)| ≤ exp(C_F (|F₁'(r)| + 1))` on `(0, 1)` for some `C_F`;
* `Ω ⊆ ℝ²` is a bounded domain with smooth boundary (`IsSmoothBoundedDomain`) and `T > 0`;
* the control bound `u_max` lies in `L^∞(Q)`, `Q = (0, T) × Ω`, and is nonnegative
  (`IsControlBound`);
* `r₀ ∈ D(F)` and `F₁'(r₀) = 0`;
* the initial data `d` are admissible for `r₀` (`InitialData.IsAdmissible`): `φ₀ ∈ W` with
  values in `D(F)`, with `φ₀ ∈ H³(Ω)` if `D(F) = ℝ` and with `φ₀ ∈ H⁴(Ω)` and
  `μ₀ = -Δφ₀ + F'(φ₀) ∈ W` if `D(F) = (0, 1)`; the points `r₀ - (φ̄₀ - r₀)⁻ - R` and
  `r₀ + (φ̄₀ - r₀)⁺ + R` lie in `D(F)`, where `φ̄₀` is the mean of `φ₀` over `Ω` and
  `R = (1/m) sup_r |h(r) - m r₀|`; `a₀ ∈ H¹(Ω)` with `a₀ > 0` a.e.; and `n₀, σ₀ ∈ W` with
  `0 ≤ σ₀ ≤ 1` a.e.

Then there are constants `K₁ > 0`, `r₋, r₊ ∈ D(F)` (`rLo`, `rHi`) and `K₂ > 0` such that for
every admissible control `u` (`u ∈ L^∞(Q)` with `0 ≤ u ≤ u_max` a.e., `IsAdmissibleControl`):
* the variational problem (2.22)–(2.27) for `u` has a solution `S` in `𝒴` with `‖S‖_𝒴 ≤ K₁`
  (`IsSolution` with bound `K₁`) and with `r₋ ≤ φ ≤ r₊` a.e. in `Q`;
* any two solutions in `𝒴` (`IsSolution` with bound `⊤`) agree a.e. in `Q` in all five
  components `φ, μ, a, n, σ`;

and for any two admissible controls `u₁`, `u₂` and solutions `S₁`, `S₂` in `𝒴` for them, the
differences of the states have the continuous-dependence norms of (2.32) at most
`K₂ ‖u₁ - u₂‖_{L²(Q)}` (`ContDepBound`). The constants are chosen before the controls, so they
depend only on `Ω`, `T`, the structure, `r₀`, the initial data and `u_max`.

Source: P. Colli, G. Gilardi, A. Signori, J. Sprekels, *Solvability and optimal control of a
multi-species Cahn–Hilliard–Keller–Segel tumor growth model*, arXiv:2407.18162v1 (2024),
Theorem 2.2 (with (2.30) and (2.31)) and Theorem 2.3 (with (2.32)); published in ESAIM: Control,
Optimisation and Calculus of Variations 31 (2025), 85. -/
theorem_wanted wellPosed_stable_separated_contDep (P : Params) (hP : P.IsAdmissible)
    {Ω : Set (E 2)} (hΩ : IsSmoothBoundedDomain Ω) {T : ℝ} (hT : 0 < T)
    {umax : ℝ × E 2 → ℝ} (humax : IsControlBound Ω T umax)
    {r₀ : ℝ} (hr₀ : r₀ ∈ P.domF) (hF₁r₀ : deriv P.F₁ r₀ = 0)
    {d : InitialData} (hd : d.IsAdmissible P Ω r₀) :
    ∃ K₁ : ℝ, 0 < K₁ ∧ ∃ rLo ∈ P.domF, ∃ rHi ∈ P.domF, ∃ K₂ : ℝ, 0 < K₂ ∧
      (∀ u, IsAdmissibleControl Ω T umax u →
        (∃ S, IsSolution P Ω T d u (ENNReal.ofReal K₁) S ∧
          ∀ᵐ z ∂(volume.restrict (cyl Ω T)), rLo ≤ S.φ.val z ∧ S.φ.val z ≤ rHi) ∧
        ∀ S S', IsSolution P Ω T d u ⊤ S → IsSolution P Ω T d u ⊤ S' →
          S.φ.val =ᵐ[volume.restrict (cyl Ω T)] S'.φ.val ∧
            S.μ.val =ᵐ[volume.restrict (cyl Ω T)] S'.μ.val ∧
            S.a.val =ᵐ[volume.restrict (cyl Ω T)] S'.a.val ∧
            S.n.val =ᵐ[volume.restrict (cyl Ω T)] S'.n.val ∧
            S.σ.val =ᵐ[volume.restrict (cyl Ω T)] S'.σ.val) ∧
      ∀ u₁ u₂, IsAdmissibleControl Ω T umax u₁ → IsAdmissibleControl Ω T umax u₂ →
        ∀ S₁ S₂, IsSolution P Ω T d u₁ ⊤ S₁ → IsSolution P Ω T d u₂ ⊤ S₂ →
          ContDepBound Ω T
            (ENNReal.ofReal K₂ * eLpNorm (u₁ - u₂) 2 (volume.restrict (cyl Ω T))) S₁ S₂

end WantedExt.Biology.CancerGenomics.MultispeciesCHKSWanted

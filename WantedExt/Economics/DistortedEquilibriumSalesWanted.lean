/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Domains.Economics.DistortedEquilibrium

/-! # Sector sales from equilibrium expenditure shares -/

namespace WantedExt.Economics.DistortedEquilibriumWanted

/-- Consider a distorted equilibrium with positive labor supply and productivities,
nonnegative input wedges, and no subsidies or public spending. The final and sector
technologies are continuous, concave and homogeneous of degree one on nonnegative bundles,
and continuously differentiable on positive bundles. Final production is strictly increasing
in each input and sector production is nondecreasing, with each sector technology also
differentiable along any positive input coordinate at a boundary bundle.

Use the equilibrium predicate and shares of `distortedEquilibrium`. Sector `i` uses `M_ij`
units of good `j`. Its intermediate share `Ω_ij = P_j M_ij / (P_i Q_i)` values that input at
its market price `P_j`, excluding the wedge. Its labor share is `ω^L_i = W L_i / (P_i Q_i)`.
The final expenditure share is `β_j = P_j Y_j / Y`, where `Y` is gross final output.

Suppose every sector has positive output and `I - Ω` is invertible. Then the row of sales
relative to labor income, `γ_i = P_i Q_i / (W L)`, equals the row `r = βᵀ (I - Ω)⁻¹` divided
by the scalar `r · ω^L`. Division is real division with zero inverse at zero.

Source: [E. Liu, *Industrial Policies in Production Networks* (§II.C, expenditure shares on
p. 1893 and the Domar weight formula before Definition 2 on p. 1894, note 4)][liu2019industrial].
The formula is specialized to the benchmark above; the source does not address the Lean
convention for division by zero. -/
theorem_wanted sales_eq_normalized_vecMul
    (S : ℕ) (L : ℝ) (hL : 0 < L)
    (F : (Fin S → ℝ) → ℝ)
    (hFcont : ContinuousOn F (Set.Ici 0))
    (hFdiff : ContDiffOn ℝ 1 F {x | ∀ j, 0 < x j})
    (hFhom : ∀ t : ℝ, 0 < t → ∀ x : Fin S → ℝ, 0 ≤ x → F (t • x) = t * F x)
    (hFstrict : ∀ x : Fin S → ℝ, 0 ≤ x → ∀ j : Fin S,
      StrictMonoOn (fun t : ℝ => F (Function.update x j t)) (Set.Ici 0))
    (hFconcave : ConcaveOn ℝ (Set.Ici 0) F)
    (z : Fin S → ℝ) (hz : ∀ i, 0 < z i)
    (Fi : Fin S → (Fin (S + 1) → ℝ) → ℝ)
    (hFicont : ∀ i, ContinuousOn (Fi i) (Set.Ici 0))
    (hFidiff : ∀ i, ContDiffOn ℝ 1 (Fi i) {u | ∀ k, 0 < u k})
    (hFiline : ∀ i, ∀ u : Fin (S + 1) → ℝ, 0 ≤ u → ∀ k, 0 < u k →
      DifferentiableAt ℝ (fun t : ℝ => Fi i (Function.update u k t)) (u k))
    (hFihom : ∀ i, ∀ t : ℝ, 0 < t → ∀ u : Fin (S + 1) → ℝ,
      0 ≤ u → Fi i (t • u) = t * Fi i u)
    (hFimono : ∀ i u v, 0 ≤ u → u ≤ v → Fi i u ≤ Fi i v)
    (hFiconcave : ∀ i, ConcaveOn ℝ (Set.Ici 0) (Fi i))
    (χ : Matrix (Fin S) (Fin S) ℝ) (hχ : ∀ i j, 0 ≤ χ i j) (e : EquilibriumData S) :
    let spec := (distortedEquilibrium S L hL F hFcont hFdiff hFhom hFstrict hFconcave z hz
      Fi hFicont hFidiff hFiline hFihom hFimono hFiconcave χ hχ).val
    let d := spec.derived e
    spec.IsEquilibrium e → (∀ i, 0 < e.Q i) → IsUnit (1 - d.Ω).det →
      let r := Matrix.vecMul d.β (1 - d.Ω)⁻¹
      d.γ = fun i => r i / (r ⬝ᵥ d.ωL)

end WantedExt.Economics.DistortedEquilibriumWanted

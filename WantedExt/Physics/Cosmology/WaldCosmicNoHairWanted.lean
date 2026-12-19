/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Data.EReal.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-! # Wald's cosmic no-hair theorem for Bianchi cosmologies -/

open Set Filter Asymptotics Real
open scoped Topology

namespace WantedExt.Physics.Cosmology

/-- **Wald's cosmic no-hair theorem.** Units `c = 8πG = 1`, `Λ > 0`, `H_Λ = √(Λ/3)`. A spatially
homogeneous spacetime `-dt² + hᵢⱼ(t) σⁱσʲ`, with `σⁱ` the left-invariant coframe of a
three-dimensional Lie group with structure constants `C` (`cosmoIsLieStructure`), has
homogeneous slices with geodesic unit normal `n = ∂_t`, mean curvature
`K = ½ tr (h⁻¹ḣ)` (`cosmoBianchiExpansion`), shear scalar `σ² = σ_{ab}σ^{ab}`
(`cosmoBianchiShearSq`) and scalar curvature `R(t)` of the left-invariant metric `h(t)`
(`cosmoLieScalarCurv`). Let `ρ = T(n, n) ≥ 0` (from the dominant energy condition) and
`S = (T - ½ tr T g)(n, n) ≥ 0` (strong energy condition). The `nn` components of
`G + Λg = T` are the Hamiltonian constraint `K²/3 = Λ + ρ + σ²/2 - R/2` and the Raychaudhuri
equation `K̇ = Λ - K²/3 - σ² - S`; these are the hypotheses, on the maximal future interval
`J = [t₀, t₊)`, `t₊ ∈ (t₀, ∞]`.

Bianchi types I–VIII are the three-dimensional real Lie algebras other than `so(3)`, i.e. those
whose Killing form `B` is not negative definite. For them, if `K(t₀) > 0`: `K ≥ 3H_Λ`,
`σ² ≥ 0`, `ρ ≥ 0` and `R ≤ 0` on `J`; if `K(t₀) = 3H_Λ coth (H_Λ c₀)` with `c₀ > 0` then
`K(t) ≤ 3H_Λ coth (H_Λ(t - t₀ + c₀))` and `K²/3 - Λ ≤ Λ / sinh² (H_Λ(t - t₀ + c₀))`; if
`K(t₀) = 3H_Λ` then `K ≡ 3H_Λ` and `σ², ρ, R` vanish; and if `t₊ = ∞` then `K → 3H_Λ` and
`σ², ρ, R = O(e^{-2H_Λ t})`. Bianchi IX is excluded: for every type, including IX, when
`R ≤ R_max < 2Λ` on `J` and `K(t₀) > 0`, the elementary consequence
`K ≥ √(3Λ - 3R_max/2) > 0` (no recollapse) holds.

Sources: R. M. Wald, "Asymptotic behavior of homogeneous cosmological models in the presence of
a positive cosmological constant", Phys. Rev. D 28 (1983), 2118–2120,
https://doi.org/10.1103/PhysRevD.28.2118; J. Wainwright and G. F. R. Ellis (eds.), *Dynamical
Systems in Cosmology*, Cambridge University Press, 1997, ISBN 978-0-521-55457-2; A. L. Besse,
*Einstein Manifolds*, Springer, 1987, Corollary 7.39 (scalar curvature of left-invariant
metrics). -/
public theorem_wanted wald_cosmic_no_hair (Λ : ℝ) (hΛ : 0 < Λ)
    (C : Fin 3 → Fin 3 → Fin 3 → ℝ) (hC : cosmoIsLieStructure C)
    (t₀ : ℝ) (tp : EReal) (htp : (t₀ : EReal) < tp)
    (J : Set ℝ) (hJ : J = {t | t₀ ≤ t ∧ (t : EReal) < tp})
    (O : Set ℝ) (hO : IsOpen O) (hJO : J ⊆ O)
    (h : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hh : ∀ i j, ContDiffOn ℝ 2 (fun t => h t i j) O)
    (hpd : ∀ t ∈ O, (h t).PosDef)
    (ρ S : ℝ → ℝ) (hρ : ∀ t ∈ J, 0 ≤ ρ t) (hS : ∀ t ∈ J, 0 ≤ S t)
    (hHam : ∀ t ∈ J, cosmoBianchiExpansion h t ^ 2 / 3 =
      Λ + ρ t + cosmoBianchiShearSq h t / 2 - cosmoLieScalarCurv C (h t) / 2)
    (hRay : ∀ t ∈ J, HasDerivAt (cosmoBianchiExpansion h)
      (Λ - cosmoBianchiExpansion h t ^ 2 / 3 - cosmoBianchiShearSq h t - S t) t) :
    let K := cosmoBianchiExpansion h
    let σSq := cosmoBianchiShearSq h
    let R := fun t => cosmoLieScalarCurv C (h t)
    let HL := Real.sqrt (Λ / 3)
    ((∃ X : Fin 3 → ℝ, X ≠ 0 ∧ 0 ≤ ∑ i, ∑ j, X i * X j * cosmoLieKilling C i j) →
      0 < K t₀ →
      (∀ t ∈ J, 3 * HL ≤ K t ∧ 0 ≤ σSq t ∧ 0 ≤ ρ t ∧ R t ≤ 0) ∧
      (∀ c₀ : ℝ, 0 < c₀ → K t₀ = 3 * HL * (cosh (HL * c₀) / sinh (HL * c₀)) →
        ∀ t ∈ J, K t ≤ 3 * HL * (cosh (HL * (t - t₀ + c₀)) / sinh (HL * (t - t₀ + c₀))) ∧
          K t ^ 2 / 3 - Λ ≤ Λ / sinh (HL * (t - t₀ + c₀)) ^ 2) ∧
      (K t₀ = 3 * HL → ∀ t ∈ J, K t = 3 * HL ∧ σSq t = 0 ∧ ρ t = 0 ∧ R t = 0) ∧
      (tp = ⊤ → Tendsto K atTop (𝓝 (3 * HL)) ∧
        σSq =O[atTop] (fun t => exp (-2 * HL * t)) ∧
        ρ =O[atTop] (fun t => exp (-2 * HL * t)) ∧
        R =O[atTop] (fun t => exp (-2 * HL * t)))) ∧
    (∀ Rmax : ℝ, (∀ t ∈ J, R t ≤ Rmax) → Rmax < 2 * Λ → 0 < K t₀ →
      ∀ t ∈ J, Real.sqrt (3 * Λ - 3 * Rmax / 2) ≤ K t)

end WantedExt.Physics.Cosmology

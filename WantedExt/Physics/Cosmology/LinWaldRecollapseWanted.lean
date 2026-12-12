/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import WantedExt.Physics.Cosmology.Common
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Order.Bounds.Basic

/-! # The Lin–Wald recollapse theorem for Bianchi IX -/

open Set Real Matrix

@[expose] public section

noncomputable section

namespace WantedExt.Physics.Cosmology

/-- The left-invariant coframe of `SU(2) ≅ S³` in Euler angles `(ψ, θ, ϕ) = (x 1, x 2, x 3)`:
row `i` holds the components of `σⁱ` along `(dψ, dθ, dϕ)`,
`σ¹ = -sin ψ dθ + cos ψ sin θ dϕ`, `σ² = cos ψ dθ + sin ψ sin θ dϕ`, `σ³ = dψ + cos θ dϕ`;
they satisfy `dσ¹ = σ² ∧ σ³` and its cyclic permutations. -/
def cosmoSU2Coframe (x : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, -sin (x 1), cos (x 1) * sin (x 2);
     0, cos (x 1), sin (x 1) * sin (x 2);
     1, 0, cos (x 2)]

/-- The Bianchi IX metric `-dt² + hᵢⱼ(t) σⁱσʲ` in coordinates `x = (t, ψ, θ, ϕ)`: the time
block is `-1`, the mixed block `0`, and the spatial block is `Aᵀ h(t) A`, `A = cosmoSU2Coframe`. -/
def cosmoBianchiIXMetric (h : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (x : Fin 4 → ℝ) :
    Matrix (Fin 4) (Fin 4) ℝ :=
  let B := (cosmoSU2Coframe x)ᵀ * h (x 0) * cosmoSU2Coframe x
  Matrix.of (Fin.cons (Fin.cons (-1 : ℝ) (0 : Fin 3 → ℝ) : Fin 4 → ℝ)
    (fun i : Fin 3 => (Fin.cons (0 : ℝ) (fun j : Fin 3 => B i j) : Fin 4 → ℝ)) :
      Fin 4 → Fin 4 → ℝ)

end WantedExt.Physics.Cosmology

end

end

namespace WantedExt.Physics.Cosmology

/-- **Lin–Wald recollapse theorem.** Units `c = 8πG = 1`, `Λ = 0`. Let
`g = -dt² + hᵢⱼ(t) σⁱσʲ` (`cosmoBianchiIXMetric`) be a Bianchi IX metric on `I × S³`, written in
Euler-angle coordinates on the chart `0 < θ < π`, with `h` of class `C²` and positive definite on
an open interval `I`, solving `G_{ab} = T_{ab}` there (`cosmoCoordEinstein`), where the matter
tensor `T` satisfies the dominant energy condition `T(v, w) ≥ 0` for all future causal `v, w`
(`cosmoIsFutureCausal`, `∂_t` future-directed) and non-negative total pressure
`∑ᵢ T(eᵢ, eᵢ) = g^{ab}T_{ab} + T(∂_t, ∂_t) ≥ 0`. Let `K = ½ tr (h⁻¹ḣ)` be the mean curvature.

Then the model cannot expand forever and has finite lifetime: `I` is bounded above and below.
Moreover a model expanding at `t₀` (`K(t₀) > 0`) began less than `3/K(t₀)` earlier, and once it
is contracting (`K(t₁) < 0`) it ends less than `3/|K(t₁)|` later; if moreover the metric or its
first derivative blows up toward the future endpoint (a future-maximal solution), then any
initially expanding model reaches a maximum of volume (`K(t₁) = 0`) and recollapses (`K < 0`
afterward).

Sources: X.-F. Lin and R. M. Wald, "Proof of the closed-universe-recollapse conjecture for
diagonal Bianchi type-IX cosmologies", Phys. Rev. D 40 (1989), 3280–3286,
https://doi.org/10.1103/PhysRevD.40.3280; X.-F. Lin and R. M. Wald, "Proof of the
closed-universe recollapse conjecture for general Bianchi type-IX cosmologies",
Phys. Rev. D 41 (1990), 2444–2448, https://doi.org/10.1103/PhysRevD.41.2444. -/
public theorem_wanted lin_wald_bianchi_ix_recollapse (I : Set ℝ) (hI : IsOpen I)
    (hIc : IsPreconnected I) (hIne : I.Nonempty)
    (h : ℝ → Matrix (Fin 3) (Fin 3) ℝ) (hh : ∀ i j, ContDiffOn ℝ 2 (fun t => h t i j) I)
    (hpd : ∀ t ∈ I, (h t).PosDef)
    (T : (Fin 4 → ℝ) → Matrix (Fin 4) (Fin 4) ℝ)
    (hEinstein : ∀ x : Fin 4 → ℝ, x 0 ∈ I → x 2 ∈ Ioo 0 π → ∀ a b,
      cosmoCoordEinstein (cosmoBianchiIXMetric h) x a b = T x a b)
    (hDEC : ∀ x : Fin 4 → ℝ, x 0 ∈ I → x 2 ∈ Ioo 0 π → ∀ v w : Fin 4 → ℝ,
      cosmoIsFutureCausal (cosmoBianchiIXMetric h) x v →
      cosmoIsFutureCausal (cosmoBianchiIXMetric h) x w → 0 ≤ cosmoMatForm (T x) v w)
    (hpress : ∀ x : Fin 4 → ℝ, x 0 ∈ I → x 2 ∈ Ioo 0 π →
      0 ≤ ∑ a, ∑ b, (cosmoBianchiIXMetric h x)⁻¹ a b * T x a b + T x 0 0) :
    let K := cosmoBianchiExpansion h
    BddAbove I ∧ BddBelow I ∧
    (∀ t₀ ∈ I, 0 < K t₀ → ∀ t ∈ I, t₀ - 3 / K t₀ < t) ∧
    (∀ t₁ ∈ I, K t₁ < 0 → ∀ t ∈ I, t < t₁ + 3 / |K t₁|) ∧
    ((∀ C : ℝ, ∀ t₀ ∈ I, ∃ t ∈ I, t₀ < t ∧
        C < ∑ i, ∑ j, (|h t i j| + |(h t)⁻¹ i j| + |cosmoMatDeriv h t i j|)) →
      ∀ t₀ ∈ I, 0 < K t₀ → ∃ t₁ ∈ I, t₀ < t₁ ∧ K t₁ = 0 ∧ ∀ t ∈ I, t₁ < t → K t < 0)

end WantedExt.Physics.Cosmology

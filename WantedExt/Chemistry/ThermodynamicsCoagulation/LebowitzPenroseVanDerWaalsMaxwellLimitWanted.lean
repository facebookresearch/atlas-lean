/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Order.LiminfLimsup

/-! # The Lebowitz–Penrose van der Waals–Maxwell Kac limit theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology

/-- The closed cube `Λ_L = [0, L]^d ⊆ ℝ^d` of side `L` and volume `L ^ d`. -/
def kacCube (d : ℕ) (L : ℝ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i, 0 ≤ x i ∧ x i ≤ L}

/-- The Boltzmann weight `exp(-β ∑_{i<j} w_γ(|xᵢ - xⱼ|))` of `N` particles at positions `x` for
the pair potential `w_γ(r) = q(r) + γ^d φ(γ r)`, where the reference potential is `+∞` for
`r < r₀`. The hard core is encoded by the factor `0` for every pair at distance `< r₀`; on
configurations with all distances `≥ r₀` only the real values of `q` on `[r₀, ∞)` enter. -/
noncomputable def kacBoltzmannWeight (d : ℕ) (β r₀ γ : ℝ) (q φ : ℝ → ℝ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (∏ i, ∏ j, if i < j ∧ dist (x i) (x j) < r₀ then (0 : ℝ) else 1) *
    Real.exp (-β * ∑ i, ∑ j,
      if i < j then q (dist (x i) (x j)) + γ ^ d * φ (γ * dist (x i) (x j)) else 0)

/-- The canonical partition function
`Z_Λ(N, γ) = (1 / N!) ∫_{Λ^N} exp(-β ∑_{i<j} w_γ(|xᵢ - xⱼ|)) dx₁ ⋯ dx_N` of `N` particles in the
cube `Λ = [0, L]^d`. For `γ = 0` the tail term `γ^d φ(γ r)` vanishes (`d ≥ 1`), so this is the
partition function of the reference potential `q` alone. -/
noncomputable def kacPartitionFunction (d : ℕ) (β r₀ γ : ℝ) (q φ : ℝ → ℝ) (L : ℝ) (N : ℕ) : ℝ :=
  (N.factorial : ℝ)⁻¹ *
    ∫ x in Set.pi Set.univ (fun _ : Fin N => kacCube d L), kacBoltzmannWeight d β r₀ γ q φ x

/-- The maximal number of points with pairwise distances at least `r₀` (centres of
non-overlapping hard spheres of diameter `r₀`) that fit in the cube `[0, L]^d`. -/
noncomputable def hardCorePackingNumber (d : ℕ) (r₀ L : ℝ) : ℕ :=
  sSup {N : ℕ | ∃ x : Fin N → EuclideanSpace ℝ (Fin d), (∀ i, x i ∈ kacCube d L) ∧
    Pairwise fun i j => r₀ ≤ dist (x i) (x j)}

/-- The close-packing density `ρ_cp` of hard spheres of diameter `r₀` in `ℝ^d`: the large-volume
limit of the maximal packing number per unit volume, written as the `limsup` as `L → ∞` (the
limit exists, so this is the limit). -/
noncomputable def closePackingDensity (d : ℕ) (r₀ : ℝ) : ℝ :=
  limsup (fun L : ℝ => (hardCorePackingNumber d r₀ L : ℝ) / L ^ d) atTop

/-- `f` is the free energy density of the pair potential `w_γ` on `(0, ρ_cp)`: for every
`ρ ∈ (0, ρ_cp)`, every sequence of cubes of sides `L_k → ∞` and particle numbers `N_k` with
`N_k / L_k^d → ρ`, `-(1 / (β L_k^d)) ln Z_{Λ_k}(N_k, γ) → f(ρ)`. -/
def IsKacFreeEnergyDensity (d : ℕ) (β r₀ γ : ℝ) (q φ : ℝ → ℝ) (ρcp : ℝ) (f : ℝ → ℝ) : Prop :=
  ∀ ρ ∈ Ioo 0 ρcp, ∀ (L : ℕ → ℝ) (N : ℕ → ℕ), Tendsto L atTop atTop →
    Tendsto (fun k => (N k : ℝ) / L k ^ d) atTop (𝓝 ρ) →
    Tendsto (fun k => -(1 / (β * L k ^ d)) *
      Real.log (kacPartitionFunction d β r₀ γ q φ (L k) (N k))) atTop (𝓝 (f ρ))

/-- The convex envelope (largest convex minorant) `CE[g]` of `g` on the convex set `s`, evaluated
at `x`: the supremum of `h(x)` over convex functions `h` on `s` with `h ≤ g` on `s`. -/
noncomputable def convexEnvelope (s : Set ℝ) (g : ℝ → ℝ) (x : ℝ) : ℝ :=
  sSup {y | ∃ h : ℝ → ℝ, ConvexOn ℝ s h ∧ (∀ z ∈ s, h z ≤ g z) ∧ y = h x}

/-- **The Lebowitz–Penrose theorem (van der Waals theory with Maxwell's rule).** Fix `d ≥ 1`,
`β > 0` and a hard-core diameter `r₀ > 0`. Let the reference potential be `+∞` on `(0, r₀)` and
given on `[r₀, ∞)` by a measurable `q`, bounded on `[r₀, ∞)`, with `|q(r)| ≤ C r^{-d-ε}` for
`r ≥ r₁` (some `C, ε, r₁ > 0`). Let the Kac tail `φ : [0, ∞) → (-∞, 0]` be bounded, not almost
everywhere zero, Riemann integrable on compact sets (encoded by Lebesgue's criterion: bounded and
continuous at almost every point of `[0, ∞)`), with `|φ(r)| ≤ C (1 + r)^{-d-ε}`, and put
`a = -(1/2) ∫_{ℝ^d} φ(|x|) dx`. For `γ > 0` the pair potential is `w_γ(r) = q(r) + γ^d φ(γ r)`.
Then, with `ρ_cp` the close-packing density:

1. `a > 0`;
2. the free energy density `f₀` of `q` alone exists on `(0, ρ_cp)` and is convex there, and for
   every `γ > 0` the free energy density `f_γ` of `w_γ` exists on `(0, ρ_cp)` and is convex;
3. for every `ρ ∈ (0, ρ_cp)`, with the thermodynamic limit taken first,
   `lim_{γ → 0⁺} f_γ(ρ) = CE[f₀(ρ) - a ρ²]`, the convex envelope on `(0, ρ_cp)`.

Where `f₀ - a ρ²` is not convex the limit is affine, the limiting pressure is constant there, and
the endpoints are the coexisting vapor and liquid densities of Maxwell's equal-area construction;
for pure hard rods in `d = 1` this is the van der Waals equation with `b = r₀`. These
consequences are stated in the source and are not separate conjuncts here.

Sources: J. L. Lebowitz and O. Penrose, *Rigorous treatment of the van der Waals–Maxwell theory
of the liquid-vapor transition*, Journal of Mathematical Physics 7 (1966), no. 1, 98–113,
https://doi.org/10.1063/1.1704821. -/
public theorem_wanted lebowitzPenrose_vanDerWaals_maxwell (d : ℕ) (hd : 1 ≤ d) (β r₀ : ℝ)
    (hβ : 0 < β) (hr₀ : 0 < r₀) (q : ℝ → ℝ) (hq_meas : Measurable q)
    (hq_bdd : ∃ M : ℝ, ∀ r, r₀ ≤ r → |q r| ≤ M)
    (hq_decay : ∃ C ε r₁ : ℝ, 0 < C ∧ 0 < ε ∧ 0 < r₁ ∧
      ∀ r, r₁ ≤ r → |q r| ≤ C * r ^ (-(d : ℝ) - ε))
    (φ : ℝ → ℝ) (hφ_bdd : ∃ M : ℝ, ∀ r, 0 ≤ r → |φ r| ≤ M)
    (hφ_nonpos : ∀ r, 0 ≤ r → φ r ≤ 0)
    (hφ_ne : ¬ ∀ᵐ r ∂(volume.restrict (Ici (0 : ℝ))), φ r = 0)
    (hφ_riemann : ∀ᵐ r ∂(volume.restrict (Ici (0 : ℝ))), ContinuousWithinAt φ (Ici 0) r)
    (hφ_decay : ∃ C ε : ℝ, 0 < C ∧ 0 < ε ∧
      ∀ r, 0 ≤ r → |φ r| ≤ C * (1 + r) ^ (-(d : ℝ) - ε)) :
    let ρcp := closePackingDensity d r₀
    let a := -(1 / 2) * ∫ x : EuclideanSpace ℝ (Fin d), φ ‖x‖
    0 < a ∧
    (∃ f₀ : ℝ → ℝ, IsKacFreeEnergyDensity d β r₀ 0 q φ ρcp f₀ ∧ ConvexOn ℝ (Ioo 0 ρcp) f₀) ∧
    (∀ γ : ℝ, 0 < γ → ∃ f : ℝ → ℝ,
      IsKacFreeEnergyDensity d β r₀ γ q φ ρcp f ∧ ConvexOn ℝ (Ioo 0 ρcp) f) ∧
    ∀ (f₀ : ℝ → ℝ) (f : ℝ → ℝ → ℝ), IsKacFreeEnergyDensity d β r₀ 0 q φ ρcp f₀ →
      (∀ γ : ℝ, 0 < γ → IsKacFreeEnergyDensity d β r₀ γ q φ ρcp (f γ)) →
      ∀ ρ ∈ Ioo 0 ρcp, Tendsto (fun γ => f γ ρ) (𝓝[>] 0)
        (𝓝 (convexEnvelope (Ioo 0 ρcp) (fun r => f₀ r - a * r ^ 2) ρ))

end WantedExt.Chemistry.ThermodynamicsCoagulation

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.MeasureTheory.Integral.IntegrableOn
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Jüngel–Stelzer and Bothe: global existence and entropy dissipation for Maxwell–Stefan

For an isothermal, isobaric ideal mixture of `n ≥ 2` species with symmetric positive
Maxwell–Stefan diffusivities `D_ij = D_ji > 0`, on a bounded Lipschitz domain `Ω ⊆ ℝ^d`,
`d ∈ {1, 2, 3}`, the Maxwell–Stefan system
`∂_t c_i + div J_i = 0`, `∇c_i = -∑_{j ≠ i} (c_j J_i - c_i J_j) / D_ij`, `∑_i J_i = 0`,
`∑_i c_i = 1`, `J_i · ν = 0` on `∂Ω`, has a global weak solution with `0 ≤ c_i ≤ 1`,
`√c_i ∈ L²_loc([0, ∞); H¹(Ω))` and conserved species masses, which dissipates the entropy
`H(c) = ∫_Ω ∑_i c_i (ln c_i - 1)` with a constant depending only on the `D_ij` and converges
exponentially in `L¹` to the homogeneous composition with the same masses. On the open
simplex the flux–force map is invertible on the zero-sum subspace.

Conventions: `Ω ⊆ EuclideanSpace ℝ (Fin d)` is open, bounded and connected with Lipschitz
boundary: near every boundary point it is the region below the graph of a Lipschitz function
over the hyperplane orthogonal to some unit vector. Species are indexed by `Fin n`. A weak
solution consists of mole fractions `c(t, x)`, fluxes `J(t, x)` and weak gradients `g(t, x)`
of `√c_i(t, ·)`; the Maxwell–Stefan relations hold a.e. with `∇c_i = 2 √c_i g_i`; the balance
laws hold in the weak form with test functions in `C_c^∞(ℝ × ℝ^d)`, whose traces on `∂Ω` are
unrestricted, which encodes both the no-flux condition and the initial data. Masses and
entropy are stated for every `t > 0` for the representative produced. The entropy uses
`0 ln 0 = 0` (Lean's `Real.log 0 = 0`).

Sources: A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for
multicomponent mixtures*, SIAM Journal on Mathematical Analysis 45 (2013), no. 4, 2421–2440,
https://doi.org/10.1137/120898164; D. Bothe, *On the Maxwell–Stefan approach to
multicomponent diffusion*, in: Parabolic Problems, Progress in Nonlinear Differential Equations
and Their Applications 80, Birkhäuser (2011), 81–93,
https://doi.org/10.1007/978-3-0348-0075-4_5.
-/

@[expose] public section

namespace WantedExt.Chemistry.StoichiometricKinetics

open MeasureTheory

/-- The divergence `div φ (x) = ∑_k ⟨e_k, Dφ(x) e_k⟩` of a vector field on `ℝ^d`.

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
noncomputable def maxwellStefanDiv {d : ℕ}
    (φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    ℝ :=
  ∑ k : Fin d, inner ℝ (EuclideanSpace.single k (1 : ℝ)) (fderiv ℝ φ x (EuclideanSpace.single k 1))

/-- `Ω` is a bounded domain with Lipschitz boundary: open, bounded and connected, and for every
boundary point `x₀` there are `ρ > 0`, a unit vector `e` and a Lipschitz `g` with
`Ω ∩ B(x₀, ρ) = {x ∈ B(x₀, ρ) : ⟨x - x₀, e⟩ < g(P(x - x₀))}`, where `P` is the orthogonal
projection onto `e^⊥`.

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
def IsMaxwellStefanLipschitzDomain {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) : Prop :=
  IsOpen Ω ∧ Bornology.IsBounded Ω ∧ IsConnected Ω ∧
    ∀ x₀ ∈ frontier Ω, ∃ (ρ : ℝ) (e : EuclideanSpace ℝ (Fin d))
      (g : EuclideanSpace ℝ (Fin d) → ℝ) (K : NNReal), 0 < ρ ∧ ‖e‖ = 1 ∧ LipschitzWith K g ∧
      ∀ x ∈ Metric.ball x₀ ρ,
        (x ∈ Ω ↔ inner ℝ (x - x₀) e < g (x - x₀ - inner ℝ (x - x₀) e • e))

/-- The Maxwell–Stefan diffusivities: `D_ij > 0` and `D_ij = D_ji` for `i ≠ j` (diagonal
entries are unused).

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
def IsMaxwellStefanDiffusivity {n : ℕ} (D : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j : Fin n, i ≠ j → 0 < D i j ∧ D i j = D j i

/-- The flux–force map `J ↦ (-∑_{j ≠ i} (c_j J_i - c_i J_j) / D_ij)_i` at composition `c`
(acting on one spatial component of the fluxes).

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
noncomputable def maxwellStefanMap {n : ℕ} (D : Fin n → Fin n → ℝ) (c J : Fin n → ℝ) :
    Fin n → ℝ :=
  fun i ↦ -∑ j ∈ Finset.univ.erase i, (c j * J i - c i * J j) / D i j

/-- Initial mole fractions: measurable on `Ω`, a.e. nonnegative with `∑_i c⁰_i = 1`.

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
def MaxwellStefanInitialData {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c₀ : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : Prop :=
  (∀ i, AEStronglyMeasurable (fun x ↦ c₀ x i) (volume.restrict Ω)) ∧
    ∀ᵐ x ∂(volume.restrict Ω), (∀ i, 0 ≤ c₀ x i) ∧ ∑ i, c₀ x i = 1

/-- `(c, J, g)` is a global weak solution of the Maxwell–Stefan system on `Ω` with data `c₀`:
`c_i`, `J_i`, `g_i` are a.e. strongly measurable on `(0, ∞) × Ω`; a.e. there `0 ≤ c_i ≤ 1`,
`∑_i c_i = 1`, `∑_i J_i = 0` and `2 √c_i g_i = -∑_{j ≠ i} (c_j J_i - c_i J_j) / D_ij`;
`‖g_i‖²` and `‖J_i‖` are integrable on `(0, T) × Ω` for every `T > 0`; for a.e. `t > 0`,
`g_i(t)` is the weak gradient of `√c_i(t)` on `Ω`; and for every `ψ ∈ C_c^∞(ℝ × ℝ^d)`,
`∫_{(0,∞) × Ω} (c_i ∂_t ψ + J_i · ∇_x ψ) + ∫_Ω c⁰_i ψ(0, ·) = 0`.

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
def MaxwellStefanIsWeakSolution {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (D : Fin n → Fin n → ℝ) (c₀ : EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (c : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
    (J g : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ i, AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ c p.1 p.2 i)
      (volume.restrict (Set.Ioi 0 ×ˢ Ω)) ∧
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ J p.1 p.2 i)
      (volume.restrict (Set.Ioi 0 ×ˢ Ω)) ∧
    AEStronglyMeasurable (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ g p.1 p.2 i)
      (volume.restrict (Set.Ioi 0 ×ˢ Ω))) ∧
  (∀ᵐ p ∂(volume.restrict (Set.Ioi 0 ×ˢ Ω)),
    (∀ i, 0 ≤ c p.1 p.2 i ∧ c p.1 p.2 i ≤ 1) ∧ ∑ i, c p.1 p.2 i = 1 ∧
    ∑ i, J p.1 p.2 i = 0 ∧
    ∀ i, (2 * Real.sqrt (c p.1 p.2 i)) • g p.1 p.2 i =
      -∑ j ∈ Finset.univ.erase i,
        (D i j)⁻¹ • (c p.1 p.2 j • J p.1 p.2 i - c p.1 p.2 i • J p.1 p.2 j)) ∧
  (∀ T : ℝ, 0 < T → ∀ i,
    IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖g p.1 p.2 i‖ ^ 2)
      (Set.Ioo 0 T ×ˢ Ω) ∧
    IntegrableOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖J p.1 p.2 i‖)
      (Set.Ioo 0 T ×ˢ Ω)) ∧
  (∀ᵐ t ∂(volume.restrict (Set.Ioi (0 : ℝ))), ∀ i,
    ∀ φ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
      ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
        ∫ x in Ω, Real.sqrt (c t x i) * maxwellStefanDiv φ x = -∫ x in Ω, inner ℝ (g t x i) (φ x)) ∧
  ∀ i, ∀ ψ : ℝ × EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) ψ → HasCompactSupport ψ →
      (∫ p in Set.Ioi 0 ×ˢ Ω, (c p.1 p.2 i * fderiv ℝ ψ p (1, 0) +
          inner ℝ (J p.1 p.2 i) (gradient (fun z ↦ ψ (p.1, z)) p.2))) +
        ∫ x in Ω, c₀ x i * ψ (0, x) = 0

/-- The mixing entropy `H(c) = ∫_Ω ∑_i c_i (ln c_i - 1) dx`.

Sources: A. Jüngel and I. V. Stelzer, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164. -/
noncomputable def maxwellStefanEntropy {d n : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d)))
    (c : EuclideanSpace ℝ (Fin d) → Fin n → ℝ) : ℝ :=
  ∫ x in Ω, ∑ i, c x i * (Real.log (c x i) - 1)

/-- Bothe, invertibility of the flux–force relations: on compositions `c ∈ (0, 1)^n` with
`∑_i c_i = 1`, the Maxwell–Stefan map sends zero-sum vectors to zero-sum vectors and is a
bijection from `{∑_i J_i = 0}` onto `{∑_i z_i = 0}`.

Sources: D. Bothe, *On the Maxwell–Stefan approach to multicomponent diffusion*, Progress in
Nonlinear Differential Equations and Their Applications 80 (2011), 81–93,
https://doi.org/10.1007/978-3-0348-0075-4_5; A. Jüngel and I. V. Stelzer, SIAM J. Math.
Anal. 45 (2013), 2421–2440, https://doi.org/10.1137/120898164. -/
public theorem_wanted maxwellStefanMap_bijective_on_zero_sum {n : ℕ}
    (D : Fin n → Fin n → ℝ) (c : Fin n → ℝ) :
    2 ≤ n → IsMaxwellStefanDiffusivity D → (∀ i, 0 < c i ∧ c i < 1) → ∑ i, c i = 1 →
      (∀ J : Fin n → ℝ, ∑ i, J i = 0 → ∑ i, maxwellStefanMap D c J i = 0) ∧
      ∀ z : Fin n → ℝ, ∑ i, z i = 0 →
        ∃! J : Fin n → ℝ, ∑ i, J i = 0 ∧ maxwellStefanMap D c J = z

/-- Jüngel–Stelzer: for `n ≥ 2` species with symmetric positive diffusivities there is
`κ > 0`, depending only on the `D_ij`, such that on every bounded Lipschitz domain
`Ω ⊆ ℝ^d`, `d ∈ {1, 2, 3}`, and for all admissible initial data `c⁰`, there is a global weak
solution with (1) conserved masses `∫_Ω c_i(t) = ∫_Ω c⁰_i`; (2) the entropy inequality
`H(c(t)) + κ ∑_i ∫_0^t ∫_Ω |∇√c_i|² ≤ H(c⁰)` for all `t > 0`; (3) exponential convergence
`∑_i ‖c_i(t) - c̄_i‖_{L¹(Ω)} ≤ C e^{-λ t}` to `c̄_i = |Ω|⁻¹ ∫_Ω c⁰_i` for some `C, λ > 0`; and
species with zero initial mass vanish identically, with zero flux, so the remaining species
form a Maxwell–Stefan system of the same type.

Sources: A. Jüngel and I. V. Stelzer, *Existence analysis of Maxwell–Stefan systems for
multicomponent mixtures*, SIAM J. Math. Anal. 45 (2013), 2421–2440,
https://doi.org/10.1137/120898164; D. Bothe, Progress in Nonlinear Differential Equations and
Their Applications 80 (2011), 81–93, https://doi.org/10.1007/978-3-0348-0075-4_5. -/
public theorem_wanted maxwellStefan_global_weak_solution_entropy_decay {n : ℕ}
    (D : Fin n → Fin n → ℝ) :
    2 ≤ n → IsMaxwellStefanDiffusivity D →
      ∃ κ : ℝ, 0 < κ ∧
        ∀ (d : ℕ) (Ω : Set (EuclideanSpace ℝ (Fin d)))
          (c₀ : EuclideanSpace ℝ (Fin d) → Fin n → ℝ),
          1 ≤ d → d ≤ 3 → IsMaxwellStefanLipschitzDomain Ω → MaxwellStefanInitialData Ω c₀ →
            ∃ (c : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → ℝ)
              (J g : ℝ → EuclideanSpace ℝ (Fin d) → Fin n → EuclideanSpace ℝ (Fin d)),
              MaxwellStefanIsWeakSolution Ω D c₀ c J g ∧
              (∀ t : ℝ, 0 < t → ∀ i, ∫ x in Ω, c t x i = ∫ x in Ω, c₀ x i) ∧
              (∀ t : ℝ, 0 < t →
                maxwellStefanEntropy Ω (c t) +
                    κ * ∑ i, ∫ p in Set.Ioo 0 t ×ˢ Ω, ‖g p.1 p.2 i‖ ^ 2 ≤
                  maxwellStefanEntropy Ω c₀) ∧
              (∃ C lam : ℝ, 0 < C ∧ 0 < lam ∧ ∀ t : ℝ, 0 < t →
                ∑ i, ∫ x in Ω, |c t x i - (volume Ω).toReal⁻¹ * ∫ y in Ω, c₀ y i| ≤
                  C * Real.exp (-lam * t)) ∧
              ∀ j, ∫ x in Ω, c₀ x j = 0 →
                ∀ᵐ p ∂(volume.restrict (Set.Ioi 0 ×ˢ Ω)), c p.1 p.2 j = 0 ∧ J p.1 p.2 j = 0

end WantedExt.Chemistry.StoichiometricKinetics

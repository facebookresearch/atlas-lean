/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! # The Brydges–Federbush Debye–Hückel exponential screening theorem -/

@[expose] public section

namespace WantedExt.Chemistry.ThermodynamicsCoagulation

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-- The charge `e_α` of species `α`: `+e` for `α = true` (cations) and `-e` for `α = false`
(anions). -/
def speciesCharge (e : ℝ) (α : Bool) : ℝ :=
  if α then e else -e

/-- The rescaled smearing profile `η(x) = a^{-3} η₁(x / a)` in `ℝ³`: it has the same integral as
`η₁`, and if `η₁` is supported in the ball of radius `1/2` then `η` is supported in the ball of
radius `a / 2`. -/
noncomputable def rescaledProfile (η₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (a : ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  a⁻¹ ^ 3 * η₁ (a⁻¹ • x)

/-- The smeared charge profile `χ = η * η`, `χ(x) = ∫ η(y) η(x - y) dy`. -/
noncomputable def smearedProfile (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, η y * η (x - y)

/-- The regularized Coulomb kernel `v = (-Δ)⁻¹ * χ`, `v(x) = ∫ χ(y) / (4π |x - y|) dy`, with
`χ = η * η`. -/
noncomputable def regularizedCoulomb (η : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ y, smearedProfile η y / (4 * Real.pi * ‖x - y‖)

/-- The Coulomb energy `U = ∑_{i<j} e_{αᵢ} e_{αⱼ} v(xᵢ - xⱼ)` of particles at positions `x` with
species `α`. -/
noncomputable def coulombEnergy {n : ℕ} (e : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin 3)) (α : Fin n → Bool) : ℝ :=
  ∑ i, ∑ j, if i < j then speciesCharge e (α i) * speciesCharge e (α j) * v (x i - x j) else 0

/-- The centred cube `Λ_L = [-L, L]³`. -/
def debyeBox (L : ℝ) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ∀ k, -L ≤ x k ∧ x k ≤ L}

/-- The grand partition function of the two-component system in `Λ_L` with equal activities
`z₊ = z₋ = z`: `Ξ_L = ∑_n (z^n / n!) ∑_{α ∈ {±}^n} ∫_{Λ_L^n} e^{-β U(x, α)} dx`. -/
noncomputable def coulombPartition (β e z : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℝ) (L : ℝ) : ℝ :=
  ∑' n : ℕ, z ^ n / n.factorial * ∑ α : Fin n → Bool,
    ∫ x in Set.pi Set.univ (fun _ : Fin n => debyeBox L), Real.exp (-β * coulombEnergy e v x α)

/-- The grand-canonical correlation function `ρ_{α₁⋯α_n}(x₁, …, x_n)` of the cube `Λ_L`: for
`x ∈ Λ_L^n`,
`Ξ_L⁻¹ ∑_m (z^{n+m} / m!) ∑_{α' ∈ {±}^m} ∫_{Λ_L^m} e^{-β U((x, y), (α, α'))} dy`, and `0`
outside `Λ_L^n`. -/
noncomputable def coulombCorrelation (β e z : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℝ) (L : ℝ)
    (n : ℕ) (α : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (Set.pi Set.univ fun _ : Fin n => debyeBox L).indicator
    (fun x => (∑' m : ℕ, z ^ (n + m) / m.factorial * ∑ α' : Fin m → Bool,
        ∫ y in Set.pi Set.univ (fun _ : Fin m => debyeBox L),
          Real.exp (-β * coulombEnergy e v (Fin.append x y) (Fin.append α α'))) /
      coulombPartition β e z v L) x

/-- The labelled configuration `{(xᵢ, αᵢ)}` (positions with species) as a multiset. -/
def labelledConfiguration {n : ℕ} (x : Fin n → EuclideanSpace ℝ (Fin 3)) (α : Fin n → Bool) :
    Multiset (EuclideanSpace ℝ (Fin 3) × Bool) :=
  Finset.univ.val.map fun i => (x i, α i)

/-- The grand-canonical Gibbs expectation `⟨F⟩_L` in `Λ_L` of an observable `F` of labelled
configurations. -/
noncomputable def coulombExpectation (β e z : ℝ) (v : EuclideanSpace ℝ (Fin 3) → ℝ) (L : ℝ)
    (F : Multiset (EuclideanSpace ℝ (Fin 3) × Bool) → ℝ) : ℝ :=
  (∑' n : ℕ, z ^ n / n.factorial * ∑ α : Fin n → Bool,
    ∫ x in Set.pi Set.univ (fun _ : Fin n => debyeBox L),
      F (labelledConfiguration x α) * Real.exp (-β * coulombEnergy e v x α)) /
    coulombPartition β e z v L

open scoped Classical in
/-- The restriction `X ∩ A` of a labelled configuration to the particles with position in `A`. -/
noncomputable def restrictLabelledConfiguration (A : Set (EuclideanSpace ℝ (Fin 3)))
    (X : Multiset (EuclideanSpace ℝ (Fin 3) × Bool)) :
    Multiset (EuclideanSpace ℝ (Fin 3) × Bool) :=
  X.filter fun p => p.1 ∈ A

/-- A bounded local observable: `F` depends only on the particles in a bounded region `A`, is
bounded, and is measurable in the positions for each fixed number of particles and species. -/
def IsBoundedLocalObservable (F : Multiset (EuclideanSpace ℝ (Fin 3) × Bool) → ℝ) : Prop :=
  (∃ A : Set (EuclideanSpace ℝ (Fin 3)), Bornology.IsBounded A ∧
    ∀ X, F X = F (restrictLabelledConfiguration A X)) ∧
  (∃ M : ℝ, ∀ X, |F X| ≤ M) ∧
  ∀ (n : ℕ) (α : Fin n → Bool), Measurable fun x : Fin n → EuclideanSpace ℝ (Fin 3) =>
    F (labelledConfiguration x α)

/-- The translate `τ_t G` of an observable, `(τ_t G)(X) = G(X - t)`, localized near `A + t`
when `G` is localized in `A`. -/
def translateObservable (t : EuclideanSpace ℝ (Fin 3))
    (G : Multiset (EuclideanSpace ℝ (Fin 3) × Bool) → ℝ)
    (X : Multiset (EuclideanSpace ℝ (Fin 3) × Bool)) : ℝ :=
  G (X.map fun p => (p.1 - t, p.2))

/-- The Debye length `ℓ_D = (β ∑_α e_α² ρ_α)^{-1/2} = (β e² ρ)^{-1/2}` of the two-component
system with total particle density `ρ`. -/
noncomputable def plasmaDebyeLength (β e ρ : ℝ) : ℝ :=
  (Real.sqrt (β * e ^ 2 * ρ))⁻¹

/-- **The Brydges–Federbush theorem (Debye screening).** Consider two species of classical point
particles in `ℝ³` with charges `±e`, `e > 0`, equal activities `z > 0` and inverse temperature
`β > 0`, interacting through the regularized Coulomb kernel `v = (-Δ)⁻¹ * χ` with `χ = η * η`,
where `η(x) = a^{-3} η₁(x/a)` for a fixed smooth radial profile `η₁ ≥ 0` supported in the ball
of radius `1/2` with `∫ η₁ = 1` (so `η` is smooth, radial, nonnegative, supported in the ball
of radius `a / 2`, with `∫ η = 1`; then `v` is bounded, positive definite, and
`v(x) = 1 / (4π |x|)` for `|x| ≥ a`). Let `ρ` be the total particle density (the limit of the
one-point densities `ρ₊ + ρ₋`), `ℓ_D = (β e² ρ)^{-1/2}` the Debye length and `ε = β e² / ℓ_D` the
plasma parameter, and hold the regularization length fixed in units of `ℓ_D`: `a = κ ℓ_D`.

Then there are `ε₀ > 0` and `c > 0` (depending on `κ` and `η₁`) such that for every
`ε ∈ (0, ε₀)`:

1. the grand-canonical correlation functions `ρ_{α₁⋯α_n}(x₁, …, x_n)` of the cubes
   `Λ_L ↑ ℝ³` converge to translation-invariant infinite-volume limits;
2. the infinite-volume state `⟨·⟩` (the limit of the finite-volume Gibbs expectations of bounded
   local observables) clusters exponentially: there is `m > 0` with `m ℓ_D ≥ c` such that for
   bounded local observables `F, G` there is `C_{F,G}` with
   `|⟨F τ_t G⟩ - ⟨F⟩⟨G⟩| ≤ C_{F,G} e^{-m |t|}` for every translation `t`;
3. in particular the truncated charge–charge correlation
   `S(x, y) = ∑_{α, α'} e_α e_{α'} (ρ_{αα'}(x, y) - ρ_α(x) ρ_{α'}(y))` decays like
   `e^{-m |x - y|}`, in contrast with the `|x - y|⁻¹` decay of the bare interaction.

The identification of the exact decay rate with `ℓ_D⁻¹` as `ε → 0` is a refinement and is not
claimed here.

Source: D. C. Brydges and P. Federbush, *Debye screening*, Communications in Mathematical Physics
73 (1980), no. 3, 197–246, https://doi.org/10.1007/bf01197700. -/
public theorem_wanted brydgesFederbush_debye_screening (κ : ℝ) (hκ : 0 < κ)
    (η₁ : EuclideanSpace ℝ (Fin 3) → ℝ) (hη₁ : ContDiff ℝ ∞ η₁) (hη₁_nonneg : ∀ x, 0 ≤ η₁ x)
    (hη₁_radial : ∀ x y, ‖x‖ = ‖y‖ → η₁ x = η₁ y)
    (hη₁_supp : tsupport η₁ ⊆ Metric.closedBall 0 (1 / 2)) (hη₁_int : ∫ x, η₁ x = 1) :
    ∃ ε₀ c : ℝ, 0 < ε₀ ∧ 0 < c ∧
      ∀ β e z a ρ : ℝ, 0 < β → 0 < e → 0 < z → 0 < a →
        (∀ x : EuclideanSpace ℝ (Fin 3), Tendsto (fun L : ℝ =>
          coulombCorrelation β e z (regularizedCoulomb (rescaledProfile η₁ a)) L 1
              (fun _ => true) (fun _ => x) +
            coulombCorrelation β e z (regularizedCoulomb (rescaledProfile η₁ a)) L 1
              (fun _ => false) (fun _ => x)) atTop (𝓝 ρ)) →
        a = κ * plasmaDebyeLength β e ρ → β * e ^ 2 / plasmaDebyeLength β e ρ < ε₀ →
        ∃ (ρlim : (n : ℕ) → (Fin n → Bool) → (Fin n → EuclideanSpace ℝ (Fin 3)) → ℝ)
          (avg : (Multiset (EuclideanSpace ℝ (Fin 3) × Bool) → ℝ) → ℝ) (m : ℝ),
          (∀ (n : ℕ) (α : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin 3)),
            Tendsto (fun L : ℝ =>
              coulombCorrelation β e z (regularizedCoulomb (rescaledProfile η₁ a)) L n α x)
              atTop (𝓝 (ρlim n α x))) ∧
          (∀ (n : ℕ) (α : Fin n → Bool) (x : Fin n → EuclideanSpace ℝ (Fin 3))
            (t : EuclideanSpace ℝ (Fin 3)), ρlim n α (fun i => x i + t) = ρlim n α x) ∧
          (∀ F, IsBoundedLocalObservable F → Tendsto (fun L : ℝ =>
            coulombExpectation β e z (regularizedCoulomb (rescaledProfile η₁ a)) L F)
            atTop (𝓝 (avg F))) ∧
          0 < m ∧ c ≤ m * plasmaDebyeLength β e ρ ∧
          (∀ F G, IsBoundedLocalObservable F → IsBoundedLocalObservable G →
            ∃ C : ℝ, ∀ t : EuclideanSpace ℝ (Fin 3),
              |avg (fun X => F X * translateObservable t G X) - avg F * avg G| ≤
                C * Real.exp (-m * ‖t‖)) ∧
          ∃ C : ℝ, ∀ x y : EuclideanSpace ℝ (Fin 3),
            |∑ α : Bool, ∑ α' : Bool, speciesCharge e α * speciesCharge e α' *
              (ρlim 2 ![α, α'] ![x, y] - ρlim 1 ![α] ![x] * ρlim 1 ![α'] ![y])| ≤
              C * Real.exp (-m * ‖x - y‖)

end WantedExt.Chemistry.ThermodynamicsCoagulation

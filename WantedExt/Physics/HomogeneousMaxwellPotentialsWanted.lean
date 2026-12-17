/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Physlib.SpaceAndTime.Time.Derivatives

/-! # Potentials from the homogeneous Maxwell equations -/

namespace WantedExt.Physics

/-- Let `Ω ⊆ ℝ³` be open and star-shaped about some point (for instance `Ω = ℝ³`, or a ball), let
`n ≥ 2`, and let `E, B : ℝ × ℝ³ → ℝ³` be jointly of class `Cⁿ` in time and space on `ℝ × Ω`, with
`∇ · B = 0` and `∇ × E = -∂ₜB` at every point of `ℝ × Ω`. Then:

* there are a scalar potential `φ` and a vector potential `A`, jointly of class `Cⁿ⁻¹` on
  `ℝ × Ω`, with `E = -∇φ - ∂ₜA` and `B = ∇ × A` at every point of `ℝ × Ω`;
* any two such pairs `(φ₁, A₁)` and `(φ₂, A₂)` of class `Cⁿ⁻¹` on `ℝ × Ω` differ by a gauge
  transformation: there is `χ` of class `Cⁿ⁻¹` on `ℝ × Ω` with `φ₂ = φ₁ - ∂ₜχ` and
  `A₂ = A₁ + ∇χ` on `ℝ × Ω` (a function of `t` alone added to `φ` is absorbed into `χ`).

Conversely, on every open set `U ⊆ ℝ × ℝ³`, potentials `φ` and `A` of class `C²` on `U` give
fields `E = -∇φ - ∂ₜA` and `B = ∇ × A` that satisfy both equations at every point of `U`.

On the region `ℝ³ \ {0}`, which is not star-shaped, the existence of a vector potential fails: for
`g ≠ 0` the static field `B(x) = g x / |x|³` has `∇ · B = 0` at every `x ≠ 0`, but no `A` of class
`C¹` on `ℝ³ \ {0}` has `∇ × A = B` at every `x ≠ 0`.

Here `Time` is identified with `ℝ` by `Time.toRealCLE`, and `Space 3` with `ℝ³` by its Euclidean
coordinates; star-shaped about `x₀` means `StarConvex ℝ x₀ Ω`, and `x / |x|³` is `‖x‖⁻³` times
the coordinate vector `Space.basis.repr x`. The fields and potentials are functions on all of
`Time × Space 3` whose values matter only on the stated sets. Regularity is `ContDiffOn` on
subsets of the product `Time × Space 3`, so it is joint in time and space, and spatial vectors lie
in `EuclideanSpace ℝ (Fin 3)`.

Source: D. Tong, *Lectures on Electromagnetism*, University of Cambridge, Section 5,
"Electromagnetism and Relativity", §5.3.1, pp. 105–106,
[lecture notes](https://www.damtp.cam.ac.uk/user/tong/em/em4.pdf): fields written as
`E = -∇φ - ∂A/∂t` and `B = ∇ × A` satisfy the two Maxwell equations without sources, and the
potentials are not determined by the fields, the freedom being the gauge transformations
`φ → φ - ∂χ/∂t`, `A → A + ∇χ` (5.12). The source does not prove that every solution of the two
equations has potentials, the regularity of the potentials, that two pairs of potentials differ by
a gauge transformation, the statements on star-shaped and open sets, or the failure on
`ℝ³ \ {0}`. -/
public theorem_wanted homogeneousMaxwell_potentials :
    (∀ (Ω : Set (Space 3)), IsOpen Ω → (∃ x₀, StarConvex ℝ x₀ Ω) →
      ∀ (n : ℕ), 2 ≤ n →
      ∀ (E B : Time → Space 3 → EuclideanSpace ℝ (Fin 3)),
      ContDiffOn ℝ n (fun p : Time × Space 3 => E p.1 p.2) (Set.univ ×ˢ Ω) →
      ContDiffOn ℝ n (fun p : Time × Space 3 => B p.1 p.2) (Set.univ ×ˢ Ω) →
      (∀ t, ∀ x ∈ Ω, Space.div (B t) x = 0) →
      (∀ t, ∀ x ∈ Ω, Space.curl (E t) x = -Time.deriv (fun s => B s x) t) →
      (∃ (φ : Time → Space 3 → ℝ) (A : Time → Space 3 → EuclideanSpace ℝ (Fin 3)),
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => φ p.1 p.2) (Set.univ ×ˢ Ω) ∧
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => A p.1 p.2) (Set.univ ×ˢ Ω) ∧
        (∀ t, ∀ x ∈ Ω, E t x = -Space.grad (φ t) x - Time.deriv (fun s => A s x) t) ∧
        (∀ t, ∀ x ∈ Ω, B t x = Space.curl (A t) x)) ∧
      ∀ (φ₁ φ₂ : Time → Space 3 → ℝ) (A₁ A₂ : Time → Space 3 → EuclideanSpace ℝ (Fin 3)),
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => φ₁ p.1 p.2) (Set.univ ×ˢ Ω) →
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => A₁ p.1 p.2) (Set.univ ×ˢ Ω) →
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => φ₂ p.1 p.2) (Set.univ ×ˢ Ω) →
        ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => A₂ p.1 p.2) (Set.univ ×ˢ Ω) →
        (∀ t, ∀ x ∈ Ω, E t x = -Space.grad (φ₁ t) x - Time.deriv (fun s => A₁ s x) t) →
        (∀ t, ∀ x ∈ Ω, B t x = Space.curl (A₁ t) x) →
        (∀ t, ∀ x ∈ Ω, E t x = -Space.grad (φ₂ t) x - Time.deriv (fun s => A₂ s x) t) →
        (∀ t, ∀ x ∈ Ω, B t x = Space.curl (A₂ t) x) →
        ∃ χ : Time → Space 3 → ℝ,
          ContDiffOn ℝ (n - 1 : ℕ) (fun p : Time × Space 3 => χ p.1 p.2) (Set.univ ×ˢ Ω) ∧
          (∀ t, ∀ x ∈ Ω, φ₂ t x = φ₁ t x - Time.deriv (fun s => χ s x) t) ∧
          (∀ t, ∀ x ∈ Ω, A₂ t x = A₁ t x + Space.grad (χ t) x)) ∧
    (∀ (U : Set (Time × Space 3)), IsOpen U →
      ∀ (φ : Time → Space 3 → ℝ) (A : Time → Space 3 → EuclideanSpace ℝ (Fin 3)),
      ContDiffOn ℝ 2 (fun p : Time × Space 3 => φ p.1 p.2) U →
      ContDiffOn ℝ 2 (fun p : Time × Space 3 => A p.1 p.2) U →
      let E : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x =>
        -Space.grad (φ t) x - Time.deriv (fun s => A s x) t
      let B : Time → Space 3 → EuclideanSpace ℝ (Fin 3) := fun t x => Space.curl (A t) x
      ∀ t x, (t, x) ∈ U →
        Space.div (B t) x = 0 ∧ Space.curl (E t) x = -Time.deriv (fun s => B s x) t) ∧
    ∀ g : ℝ, g ≠ 0 →
      let B : Space 3 → EuclideanSpace ℝ (Fin 3) := fun x =>
        (g / ‖x‖ ^ 3) • Space.basis.repr x
      (∀ x : Space 3, x ≠ 0 → Space.div B x = 0) ∧
      ¬ ∃ A : Space 3 → EuclideanSpace ℝ (Fin 3),
        ContDiffOn ℝ 1 A {x : Space 3 | x ≠ 0} ∧
        ∀ x : Space 3, x ≠ 0 → Space.curl A x = B x

end WantedExt.Physics

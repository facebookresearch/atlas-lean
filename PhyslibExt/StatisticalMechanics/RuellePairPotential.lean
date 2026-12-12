/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.EReal.BigOperators
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.NullMeasurable

/-!

# Ruelle stability, temperedness, and superstability of pair potentials

Ruelle's three conditions on a pair potential, bundled with their defining characterizations.

## i. Overview

For a measurable even pair potential on Euclidean space with values in the extended reals,
`WantedExt.StatisticalMechanics.ruelle_pair_potential_properties` records Ruelle's stability,
temperedness from above and superstability predicates, together with their defining
equivalences, in terms of the pair energy and the unit-cube density penalty. The declarations
keep the full names under which they were stated with the wanted definition, so their pages
stay linked.

## ii. Key results

- `WantedExt.StatisticalMechanics.ruelle_pair_potential_properties` : the three predicates.

## iii. Table of contents

- A. Pair energy, unit cubes and the density penalty
- B. Stability, temperedness and superstability

## iv. References

- D. Ruelle, *Statistical Mechanics: Rigorous Results* (1969), Chapter 3.
- D. Ruelle, *Superstable interactions in classical statistical mechanics* (1970), §1.

-/

@[expose] public section

open MeasureTheory
open scoped BigOperators

namespace WantedExt.StatisticalMechanics

/-!

## A. Pair energy, unit cubes and the density penalty

-/

/-- The pair energy, counting each pair of distinct particle indices once. -/
noncomputable def ruellePairEnergy {d N : ℕ}
    (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : EReal :=
  ∑ i : Fin N, ∑ j ∈ Finset.univ.filter (fun j : Fin N => i < j), Φ (x i - x j)

/-- The integer index of the half-open unit cube containing a point. -/
noncomputable def ruelleCubeIndex {d : ℕ}
    (z : EuclideanSpace ℝ (Fin d)) : Fin d → ℤ :=
  fun k => ⌊z k⌋

/-- The number of particles in the cube `r + [0, 1)^d`. -/
noncomputable def ruelleCubeOccupancy {d N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (r : Fin d → ℤ) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => ruelleCubeIndex (x i) = r).card

/-- Sum $A n_r^2 - B n_r$ over the occupied unit cubes, where $n_r$ is the number of particles in
cube $r$. Unoccupied cubes contribute zero. -/
noncomputable def ruelleDensityPenalty {d N : ℕ} (A B : ℝ)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact ∑ r ∈ Finset.univ.image (fun i => ruelleCubeIndex (x i)),
    (A * (ruelleCubeOccupancy x r : ℝ) ^ 2 - B * (ruelleCubeOccupancy x r : ℝ))

/-!

## B. Stability, temperedness and superstability

-/

/-- Specify Ruelle's stability, temperedness from above, and superstability predicates for a
Lebesgue-measurable even pair potential on Euclidean `ℝ^d`, with `d ≥ 1`. The three components
are fixed by their defining equivalences; they need not hold for an arbitrary potential.

`EReal` permits the hard-core value `+∞`; `hfiniteBelow` excludes `−∞` at every point.
`NullMeasurable Φ volume` means measurability for completed Lebesgue measure. Configurations
may have coincident particles. The pair sum gives `U₀ = U₁ = 0`.

Stability requires one `B ≥ 0` with `U_N ≥ −B N` for all `N ≥ 1` and configurations.
Temperedness requires `R₀ > 0`, `C ≥ 0`, and `λ > d` with
`Φ(z) ≤ C ‖z‖^(−λ)` whenever `‖z‖ ≥ R₀`, controlling the tail from above.
Superstability requires `A > 0` and `B ≥ 0` with
`U_N ≥ ∑_r (A n_r² − B n_r)` for all `N ≥ 1` and configurations. Coordinatewise floor
indexes exactly the cubes `r + [0, 1)^d`; the sum is finite because only occupied cubes
contribute. Lower regularity is a separate condition.

Source: D. Ruelle, *Statistical Mechanics: Rigorous Results* (1969), Chapter 3,
Definitions 3.2.1 and 3.2.2, https://doi.org/10.1142/4090.

Source: D. Ruelle, “Superstable interactions in classical statistical mechanics”,
*Communications in Mathematical Physics* 18 (1970), 127–159, §1,
https://doi.org/10.1007/BF01646091. -/
@[nolint unusedArguments defsWithUnderscore]
def ruelle_pair_potential_properties
    (d : ℕ) (hd : 1 ≤ d) (Φ : EuclideanSpace ℝ (Fin d) → EReal)
    (hfiniteBelow : ∀ z, Φ z ≠ ⊥)
    (hmeasurable : NullMeasurable Φ volume)
    (heven : ∀ z, Φ (-z) = Φ z) :
    { properties : Prop × Prop × Prop //
      (properties.1 ↔ ∃ B : ℝ, 0 ≤ B ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
          ((-B * (N : ℝ) : ℝ) : EReal) ≤ ruellePairEnergy Φ x) ∧
      (properties.2.1 ↔ ∃ R₀ C lam : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ (d : ℝ) < lam ∧
        ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ →
          Φ z ≤ ((C * ‖z‖ ^ (-lam) : ℝ) : EReal)) ∧
      (properties.2.2 ↔ ∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
          (ruelleDensityPenalty A B x : EReal) ≤ ruellePairEnergy Φ x) } :=
  ⟨((∃ B : ℝ, 0 ≤ B ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
          ((-B * (N : ℝ) : ℝ) : EReal) ≤ ruellePairEnergy Φ x),
      (∃ R₀ C lam : ℝ, 0 < R₀ ∧ 0 ≤ C ∧ (d : ℝ) < lam ∧
        ∀ z : EuclideanSpace ℝ (Fin d), R₀ ≤ ‖z‖ →
          Φ z ≤ ((C * ‖z‖ ^ (-lam) : ℝ) : EReal)),
      (∃ A B : ℝ, 0 < A ∧ 0 ≤ B ∧
        ∀ (N : ℕ), 1 ≤ N → ∀ x : Fin N → EuclideanSpace ℝ (Fin d),
          (ruelleDensityPenalty A B x : EReal) ≤ ruellePairEnergy Φ x)),
    Iff.rfl, Iff.rfl, Iff.rfl⟩

end WantedExt.StatisticalMechanics

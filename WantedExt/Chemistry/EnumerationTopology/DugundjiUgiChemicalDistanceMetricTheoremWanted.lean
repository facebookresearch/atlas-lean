/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.GroupTheory.Perm.Basic
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Algebra.Group.Int.Even

/-! # Dugundji–Ugi chemical distance -/

@[expose] public section

namespace WantedExt.Chemistry.EnumerationTopology

/-- Total valence electrons `σ(B) = ∑ᵢⱼ bᵢⱼ`. -/
def valenceElectrons {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) : ℕ := ∑ i, ∑ j, B i j

/-- `𝓑_N`: symmetric be-matrices over `ℤ≥0` (bond orders off the diagonal, free valence
electrons on it) with `σ(B) = N`. -/
def beMatrices (n N : ℕ) : Set (Matrix (Fin n) (Fin n) ℕ) :=
  {B | B.IsSymm ∧ valenceElectrons B = N}

/-- Reaction matrix: symmetric integer matrix with entry sum `0`. -/
def IsReactionMatrix {n : ℕ} (R : Matrix (Fin n) (Fin n) ℤ) : Prop :=
  R.IsSymm ∧ ∑ i, ∑ j, R i j = 0

/-- The integer matrix underlying a be-matrix. -/
def beToInt {n : ℕ} (B : Matrix (Fin n) (Fin n) ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  B.map fun x : ℕ => (x : ℤ)

/-- Chemical distance `d(B, E) = ∑ᵢⱼ |eᵢⱼ - bᵢⱼ|`. -/
def chemDist {n : ℕ} (B E : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, ∑ j, ((E i j : ℤ) - (B i j : ℤ)).natAbs

/-- Renumbering `(p • B)ᵢⱼ = B (p⁻¹ i) (p⁻¹ j)`. -/
def beAct {n : ℕ} (p : Equiv.Perm (Fin n)) (B : Matrix (Fin n) (Fin n) ℕ) :
    Matrix (Fin n) (Fin n) ℕ :=
  B.submatrix ⇑p⁻¹ ⇑p⁻¹

/-- `d_min(B, E) = min_{p ∈ 𝔖} d(p • B, E)` over element-preserving permutations. -/
noncomputable def minChemDist {n : ℕ} {Elt : Type} (el : Fin n → Elt)
    (B E : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ⨅ p : {p : Equiv.Perm (Fin n) // el ∘ ⇑p = el}, chemDist (beAct p.1 B) E

/-- Dugundji–Ugi: (1) `E - B` is a reaction matrix, `B + R ∈ 𝓑_N` iff its entries are
nonnegative, and reaction matrices form an additive group; (2) `d` is an even-valued metric on
`𝓑_N`; (3) `d` is `𝔖`-invariant and `d_min` is an attained, well-defined metric on `𝓑_N / 𝔖`.

Source: J. Dugundji and I. Ugi, *An algebraic model of constitutional chemistry as a basis for
chemical computer programs*, Fortschr. Chem. Forsch. 39 (1973), 19–64,
https://doi.org/10.1007/bfb0051317. -/
public theorem_wanted dugundji_ugi_chemical_distance :
    ∀ (n N : ℕ) (Elt : Type) (el : Fin n → Elt),
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, IsReactionMatrix (beToInt E - beToInt B)) ∧
      (∀ B ∈ beMatrices n N, ∀ R : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R →
        ((∃ C ∈ beMatrices n N, beToInt C = beToInt B + R) ↔ ∀ i j, 0 ≤ (B i j : ℤ) + R i j)) ∧
      IsReactionMatrix (0 : Matrix (Fin n) (Fin n) ℤ) ∧
      (∀ R S : Matrix (Fin n) (Fin n) ℤ, IsReactionMatrix R → IsReactionMatrix S →
        IsReactionMatrix (R + S) ∧ IsReactionMatrix (-R)) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (chemDist B E = 0 ↔ B = E) ∧ chemDist B E = chemDist E B ∧
        chemDist B C ≤ chemDist B E + chemDist E C ∧ Even (chemDist B E)) ∧
      (∀ p : Equiv.Perm (Fin n), el ∘ ⇑p = el → ∀ B ∈ beMatrices n N,
        beAct p B ∈ beMatrices n N ∧
        ∀ E ∈ beMatrices n N, chemDist (beAct p B) (beAct p E) = chemDist B E) ∧
      (∀ B ∈ beMatrices n N, ∀ E ∈ beMatrices n N, ∀ C ∈ beMatrices n N,
        (∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧
          minChemDist el B E = chemDist (beAct p B) E) ∧
        (∀ p q : Equiv.Perm (Fin n), el ∘ ⇑p = el → el ∘ ⇑q = el →
          minChemDist el (beAct p B) (beAct q E) = minChemDist el B E) ∧
        (minChemDist el B E = 0 ↔ ∃ p : Equiv.Perm (Fin n), el ∘ ⇑p = el ∧ beAct p B = E) ∧
        minChemDist el B E = minChemDist el E B ∧
        minChemDist el B C ≤ minChemDist el B E + minChemDist el E C)

end WantedExt.Chemistry.EnumerationTopology

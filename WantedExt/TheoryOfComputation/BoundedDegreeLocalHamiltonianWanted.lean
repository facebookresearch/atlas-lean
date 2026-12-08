/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QMA.Definitions
public import Mathlib.Analysis.Matrix.PosDef

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.BoundedDegreeLocalHamiltonianWanted

open scoped BigOperators ComplexOrder

abbrev QubitMatrix (n : ℕ) := Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ

/-- The operator is a matrix on `S` tensored with the identity on its complement. -/
def ActsOn (n : ℕ) (A : QubitMatrix n) (S : Finset (Fin n)) : Prop :=
  ∃ B : Matrix (S → Bool) (S → Bool) ℂ, ∀ x y : Fin (2 ^ n),
    A x y = if (∀ q : Fin n, q ∉ S → Nat.testBit x.val q.val = Nat.testBit y.val q.val)
      then B (fun q => Nat.testBit x.val q.val.val) (fun q => Nat.testBit y.val q.val.val)
      else 0

/-- Specifications of the local-Hamiltonian definitions, with terms indexed by occurrences. -/
structure LocalHamiltonianDefinitions where
  total : (n m : ℕ) → (Fin m → QubitMatrix n) → QubitMatrix n
  total_eq : ∀ (n m : ℕ) (h : Fin m → QubitMatrix n), total n m h = ∑ j, h j
  total_encoded : ∀ (n : ℕ) (terms : List LocalTerm),
    total n terms.length (fun j => embedTerm n (terms.get j)) = hamiltonian n terms
  isLocal : (n k ℓ m : ℕ) → (Fin m → QubitMatrix n) → Prop
  isLocal_iff : ∀ (n k ℓ m : ℕ) (h : Fin m → QubitMatrix n),
    isLocal n k ℓ m h ↔
      (∀ j, (h j).PosSemidef ∧ (1 - h j).PosSemidef) ∧
      ∃ S : Fin m → Finset (Fin n),
        (∀ j, (S j).card ≤ k ∧ ActsOn n (h j) (S j)) ∧
        ∀ q : Fin n, (Finset.univ.filter (fun j => q ∈ S j)).card ≤ ℓ
  energy : (n : ℕ) → QubitMatrix n → QubitMatrix n → ℝ
  energy_eq : ∀ (n : ℕ) (H ρ : QubitMatrix n),
    H.IsHermitian → ρ.PosSemidef → ρ.trace = 1 →
      (energy n H ρ : ℂ) = (H * ρ).trace
  relativeEnergy : (n m : ℕ) → QubitMatrix n → QubitMatrix n → ℝ → Prop
  relativeEnergy_iff : ∀ (n m : ℕ) (H : QubitMatrix n) (hH : H.IsHermitian)
      (ρ : QubitMatrix n) (ε : ℝ),
    ρ.PosSemidef → ρ.trace = 1 →
      (relativeEnergy n m H ρ ε ↔ energy n H ρ ≤ groundEnergy H hH + ε * (m : ℝ))
  frustrationFree : (n : ℕ) → QubitMatrix n → Prop
  frustrationFree_iff : ∀ (n : ℕ) (H : QubitMatrix n) (hH : H.IsHermitian),
    frustrationFree n H ↔ groundEnergy H hH = 0
  commuting : (n m : ℕ) → (Fin m → QubitMatrix n) → Prop
  commuting_iff : ∀ (n m : ℕ) (h : Fin m → QubitMatrix n),
    commuting n m h ↔ ∀ j j' : Fin m, h j * h j' = h j' * h j

/-- A family with fixed locality and degree bounds; its term count may vary with `n`. -/
structure LocalHamiltonianFamily (D : LocalHamiltonianDefinitions) (k ℓ : ℕ) where
  termCount : ℕ → ℕ
  terms : (n : ℕ) → Fin (termCount n) → QubitMatrix n
  locality : ∀ n, D.isLocal n k ℓ (termCount n) (terms n)

def LocalHamiltonianFamily.matrix {D : LocalHamiltonianDefinitions} {k ℓ : ℕ}
    (F : LocalHamiltonianFamily D k ℓ) (n : ℕ) : QubitMatrix n :=
  D.total n (F.termCount n) (F.terms n)

def LocalHamiltonianFamily.energy {D : LocalHamiltonianDefinitions} {k ℓ : ℕ}
    (F : LocalHamiltonianFamily D k ℓ) (n : ℕ) (ρ : QubitMatrix n) : ℝ :=
  D.energy n (F.matrix n) ρ

def LocalHamiltonianFamily.relativeEnergy {D : LocalHamiltonianDefinitions} {k ℓ : ℕ}
    (F : LocalHamiltonianFamily D k ℓ) (ρ : (n : ℕ) → QubitMatrix n) (ε : ℕ → ℝ) : Prop :=
  ∀ n, (ρ n).PosSemidef ∧ (ρ n).trace = 1 ∧
    D.relativeEnergy n (F.termCount n) (F.matrix n) (ρ n) (ε n)

def LocalHamiltonianFamily.frustrationFree {D : LocalHamiltonianDefinitions} {k ℓ : ℕ}
    (F : LocalHamiltonianFamily D k ℓ) : Prop :=
  ∀ n, D.frustrationFree n (F.matrix n)

def LocalHamiltonianFamily.commuting {D : LocalHamiltonianDefinitions} {k ℓ : ℕ}
    (F : LocalHamiltonianFamily D k ℓ) : Prop :=
  ∀ n, D.commuting n (F.termCount n) (F.terms n)

/-- Definitions of bounded-degree local Hamiltonian families and their energy refinements.
For each `n`, `k`, `ℓ`, and `m`, a `(k, ℓ)`-local Hamiltonian is the sum of `m` positive
contractions, each supported on at most `k` qubits, with each qubit in at most `ℓ` term
supports. The definitions include energy and relative energy for all mixed states, and
frustration-free and commuting Hamiltonians. `LocalHamiltonianFamily` connects these
refinements to families with fixed `k` and `ℓ`. Zero terms are allowed; relative energy
uses `ε * m` without division.

The encoded 2-local Hamiltonian is recovered by `total_encoded`; arbitrary `k` uses
`ActsOn` and does not impose rational entries or the encoded validity predicate's
Frobenius-norm restriction. A mixed state is expressed directly by positive semidefiniteness
and trace one. Hermiticity ensures its energy equals the real-valued trace exactly.

Sources: A. Anshu, N. P. Breuckmann, and C. Nirkhe, "NLTS Hamiltonians from good quantum
codes", STOC (2023), arXiv:2206.13228; D. Aharonov, I. Arad, and T. Vidick,
"The quantum PCP conjecture", ACM SIGACT News 44(2) (2013), arXiv:1309.7495. -/
public def_wanted bounded_degree_local_hamiltonian_definitions : LocalHamiltonianDefinitions

end Cslib.Complexity.Classes.QMA.BoundedDegreeLocalHamiltonianWanted

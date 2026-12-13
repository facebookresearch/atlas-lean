/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.QuantumGates.StateCircuitDepth
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Sets
public import Mathlib.InformationTheory.Hamming

/-!
# Output distributions of shallow circuits do not concentrate on two distant sets
-/

@[expose] public section

namespace Cslib.ShallowCircuitConcentrationWanted

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QuantumGates
open scoped BigOperators

set_option autoImplicit false

/-- The product-basis vector labelled by `x`, with the columns of `B i` giving the
orthonormal basis of qubit `i`. Computational indices use the existing low-order-bit layout. -/
noncomputable def productBasisVector {n : ℕ}
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin n → Fin 2) :
    Fin (2 ^ n) → ℂ :=
  fun s => ∏ i : Fin n, (B i : Matrix (Fin 2) (Fin 2) ℂ) (qBit i.val s.val) (x i)

/-- The Born-rule probability of outcomes in `S` when the density matrix `ρ` is measured
in the product basis `B`: the sum of `⟨b_x|ρ|b_x⟩` over `x ∈ S`. -/
noncomputable def productBasisMass {n : ℕ}
    (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ)
    (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ) (S : Set (Fin n → Fin 2)) : ℝ := by
  classical
  exact ∑ x ∈ S.toFinset,
    (star (productBasisVector B x) ⬝ᵥ ρ.mulVec (productBasisVector B x)).re

/-- **Shallow-circuit two-set concentration bound.** There are universal constants
`C, c > 0` such that, for every state `ρ` on `n ≥ 1` qubits prepared in depth at most `d`,
every product basis `B`, and any two sets of outcomes at Hamming distance at least `D ≥ 0`,
their measurement probabilities satisfy
`p(S₁) * p(S₂) ≤ 4 * exp (-D² / (C * 2^(c*d) * n))`.
The constants are independent of the state, number of qubits, depth, basis and sets;
`C * 2^(c*d)` makes the denominator `2^{O(d)}` explicit, including depth zero.
The computational basis is `B i = 1`; choosing the Hadamard matrix at each qubit gives
the X basis. Preparation uses the existing `IsPreparedInDepth` model of arbitrary
two-qubit unitary gates, disjoint layers, and discarded ancillas, with no geometric
locality restriction, as in the definition underlying `IsTrivialStateFamily`.
The condition `n ≥ 1` is the nonempty output-register condition in Eldar and Harrow's
Theorem 42; `D` is allowed to be any nonnegative real lower bound on Hamming distance.

Sources: Anurag Anshu and Chinmay Nirkhe, "Circuit lower bounds for low-energy states of
quantum code Hamiltonians", ITCS (2022), arXiv:2011.02044 (Fact 31 and the approximate
ground-state projector argument); Lior Eldar and Aram W. Harrow, "Local Hamiltonians
whose ground states are hard to approximate", FOCS (2017), arXiv:1510.02082;
Anurag Anshu, Nikolas P. Breuckmann and Chinmay Nirkhe, "NLTS Hamiltonians from good
quantum codes", STOC (2023), arXiv:2206.13228. -/
public theorem_wanted shallow_circuit_two_set_bound :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (n : ℕ) (hn : 0 < n) (d : ℕ)
        (ρ : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (hρ : IsPreparedInDepth n ρ d)
        (B : Fin n → Matrix.unitaryGroup (Fin 2) ℂ)
        (S₁ S₂ : Set (Fin n → Fin 2)) (D : ℝ) (hD : 0 ≤ D)
        (hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, D ≤ (hammingDist x y : ℝ)),
        productBasisMass ρ B S₁ * productBasisMass ρ B S₂ ≤
          4 * Real.exp (-(D ^ 2) / (C * Real.rpow 2 (c * (d : ℝ)) * (n : ℝ)))

end Cslib.ShallowCircuitConcentrationWanted

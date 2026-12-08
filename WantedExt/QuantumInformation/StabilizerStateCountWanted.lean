/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.TheoryOfComputation.StabilizerGroup
public import CSLibExt.Coding.PauliGroup
public import Mathlib.SetTheory.Cardinal.NatCard
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The number of stabilizer states

Wanted statement: the number of `n`-qubit stabilizer states, counted up to global phase, is
`2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)`, with
`Real.logb 2 N_n / n ^ 2 → 1 / 2`.
-/

@[expose] public section

open scoped BigOperators

namespace WantedExt.QuantumInformation.StabilizerStateCountWanted

open Cslib.StabilizerGroupWanted
open Cslib.CodingTheory

/-- **The number of `n`-qubit stabilizer states up to global phase.** The type of `n`-qubit
stabilizer states is the subtype of vectors admitting some stabilizer group
(`Cslib.StabilizerGroupWanted.IsStabilizerState`); two states are identified when they differ by
a global phase, that is `φ = c • ψ` for some `c : ℂ` with `‖c‖ = 1`, the uniqueness relation of
`Cslib.StabilizerGroupWanted.stabilizer_group_state`. The count is the `Nat.card` of the `Quot`
by this relation (hence `0` if there were infinitely many classes). -/
noncomputable def stabilizerStateCount (n : ℕ) : ℕ :=
  Nat.card (Quot fun ψ φ : {ψ : (Fin n → ZMod 2) → ℂ // ∃ S : Subgroup (PauliGroup n),
    IsStabilizerState S ψ} =>
    ∃ c : ℂ, ‖c‖ = 1 ∧ φ.val = c • ψ.val)

/-- **The number of `n`-qubit stabilizer states.** Counted up to global phase, the number is
`N_n = 2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)` for every `n`, and
`Real.logb 2 N_n / n ^ 2 → 1 / 2`, i.e. `N_n = 2 ^ ((1 / 2 + o(1)) * n ^ 2)`;
for example `N_1 = 6`: the states `|0⟩`, `|1⟩`, `|±⟩` and `(|0⟩ ± i|1⟩) / √2`.

Source: S. Aaronson and D. Gottesman, _Improved simulation of stabilizer circuits_,
Phys. Rev. A 70 (2004), 052328, arXiv:quant-ph/0406196, Section II, Proposition 2 and its proof. -/
public theorem_wanted stabilizerStateCount_eq :
  (∀ n, stabilizerStateCount n = 2 ^ n * ∏ k ∈ Finset.range n, (2 ^ (n - k) + 1)) ∧
  Filter.Tendsto (fun n : ℕ => Real.logb 2 (stabilizerStateCount n : ℝ) / (n : ℝ) ^ 2)
    Filter.atTop (nhds (1 / 2 : ℝ))

end WantedExt.QuantumInformation.StabilizerStateCountWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Algebra.BigOperators.Finsupp.Basic

/-! # Unique recovery of a symbolic mass-action network -/

@[expose] public section

namespace WantedExt.Biology.MassActionUniquenessWanted

open MathlibExt.Biology.Dynamics.ComplexBalanced
open scoped BigOperators

/-- Canonical coefficients of an ODE linear in parameter symbols: the key `(p, a)`
represents `k_p x^a`, and its value is the integer coefficient vector across species.
Finite support combines repeated terms and omits identically zero coefficient vectors. -/
abbrev SymbolicODE (S P : Type*) := (P × (S → ℕ)) →₀ (S → ℤ)

/-- The symbolic mass-action coefficients, using integer stoichiometric displacements. -/
noncomputable def massActionCoefficients {S P ρ : Type*} [Fintype ρ]
    (N : ReactionNetwork S ρ) (label : ρ → P) : SymbolicODE S P := by
  classical
  exact ∑ r, Finsupp.single (label r, N.src r)
    (fun s => (N.prod r s : ℤ) - N.src r s)

/-- Evaluation of the symbolic ODE at arbitrary real parameter and species values. -/
noncomputable def evaluateODE {S P : Type*} [Fintype S]
    (C : SymbolicODE S P) (k : P → ℝ) (x : S → ℝ) : S → ℝ :=
  fun s => C.sum fun j c => k j.1 * (∏ t, x t ^ j.2 t) * (c s : ℝ)

/-- Evaluating symbolic coefficients gives the existing numerical mass-action field. -/
theorem evaluateODE_massActionCoefficients {S P ρ : Type*} [Fintype S] [Fintype ρ]
    (N : ReactionNetwork S ρ) (label : ρ → P) (k : P → ℝ) (x : S → ℝ) :
    evaluateODE (massActionCoefficients N label) k x =
      N.massActionField (fun r => k (label r)) x := by
  classical
  funext s
  unfold evaluateODE massActionCoefficients ReactionNetwork.massActionField
  rw [← Finsupp.sum_finsetSum_index (by intro j; simp)
    (by intro j c d; simp [mul_add])]
  simp

/-- Conditions 2 and 3: no void reactions, and distinct labels for equal reactants.
Condition 1 is encoded by `massActionCoefficients` with labels in the parameter alphabet. -/
def Admissible {S P ρ : Type*} (N : ReactionNetwork S ρ) (label : ρ → P) : Prop :=
  (∀ r, N.src r ≠ N.prod r) ∧ Function.Injective (fun r => (label r, N.src r))

/-- One reconstructed reaction for each nonzero `(parameter, monomial)` coefficient vector.
Products are totalized with `Int.toNat`; the wanted result requires nonnegativity before
asserting that this network realizes the ODE. -/
def reconstructedNetwork {S P : Type*} (C : SymbolicODE S P) :
    ReactionNetwork S ↥C.support where
  src j := j.val.2
  prod j s := ((j.val.2 s : ℤ) + C j.val s).toNat

/-- The parameter symbol belonging to a reconstructed reaction. -/
def reconstructedLabel {S P : Type*} (C : SymbolicODE S P) : ↥C.support → P :=
  fun j => j.val.1

/-- **Uniqueness and constructive recovery of a mass-action network.** For finite species
and a finite alphabet of symbolic parameters, an integer-coefficient ODE linear in those
parameters has a realization satisfying Conditions 1–3 exactly when every reconstructed
product coordinate is nonnegative. In that case, its canonical network has exactly one
reaction per distinct nonzero `(parameter, reactant monomial)` coefficient vector, with
products `b_s = a_s + c_s`. Every admissible realization is equivalent to this canonical
network by a bijection preserving the parameter, reactants, and products; hence any two
realizations differ only by reaction indexing. Equality of `SymbolicODE` compares collected
coefficients, accounting for elementary algebraic rewriting, rather than specializing
parameter symbols to numerical rates. A negative reconstructed coordinate excludes a
realization by the existence equivalence. Empty networks and empty alphabets are allowed.

Source: S. Soliman and M. Heiner, "A unique transformation from ordinary differential
equations to reaction networks", PLoS ONE 5 (2010), e14284, Methods, Conditions 1–3,
Lemmas 1–2, Theorem 1 and Example 4, https://doi.org/10.1371/journal.pone.0014284. -/
public theorem_wanted massAction_unique_reconstruction {S P : Type*}
    [Fintype S] [Fintype P] (C : SymbolicODE S P) :
    ((∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) ↔
      ∃ (m : ℕ) (N : ReactionNetwork S (Fin m)) (label : Fin m → P),
        Admissible N label ∧ massActionCoefficients N label = C) ∧
    ((∀ j ∈ C.support, ∀ s, 0 ≤ (j.2 s : ℤ) + C j s) →
      Admissible (reconstructedNetwork C) (reconstructedLabel C) ∧
      massActionCoefficients (reconstructedNetwork C) (reconstructedLabel C) = C ∧
      ∀ (j : ↥C.support) s,
        ((reconstructedNetwork C).prod j s : ℤ) = (j.val.2 s : ℤ) + C j.val s) ∧
    (∀ (ρ : Type*) [Fintype ρ] (N : ReactionNetwork S ρ) (label : ρ → P),
      Admissible N label → massActionCoefficients N label = C →
      ∃ e : ρ ≃ ↥C.support, ∀ r,
        (e r).val = (label r, N.src r) ∧
        N.prod r = (reconstructedNetwork C).prod (e r))

end WantedExt.Biology.MassActionUniquenessWanted

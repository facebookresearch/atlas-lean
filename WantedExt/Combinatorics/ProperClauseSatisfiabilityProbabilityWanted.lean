/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Combinatorics.RandomThreeSat

/-! # Counting probability for ordered proper-clause formulas -/

@[expose] public section

namespace MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

open scoped BigOperators

/-- Variables with specified signs in an optional-sign clause. -/
def support (n : ℕ) (c : Fin n → Option Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => (c i).isSome)

/-- A proper clause specifies signs on exactly `k` distinct variables. -/
abbrev ProperClause (n k : ℕ) :=
  { c : Fin n → Option Bool // (support n c).card = k }

/-- A `k`-element support with Boolean signs defined only on that support. -/
abbrev SignedClause (n k : ℕ) :=
  Σ s : { s : Finset (Fin n) // s.card = k }, ↥s.val → Bool

/-- An ordered formula, with repetitions permitted. -/
abbrev ProperFormula (n k m : ℕ) := Fin m → ProperClause n k

/-- An assignment satisfies a clause by agreeing with one specified sign. -/
def ClauseSatisfied (n k : ℕ) (a : Fin n → Bool) (c : ProperClause n k) : Prop :=
  ∃ i : Fin n, c.val i = some (a i)

/-- One assignment satisfies every clause of the formula. -/
def FormulaSatisfiable (n k m : ℕ) (F : ProperFormula n k m) : Prop :=
  ∃ a : Fin n → Bool, ∀ j : Fin m, ClauseSatisfied n k a (F j)

open Classical in
/-- The real counting probability of an event, using totalized division. -/
noncomputable def formulaProbability (n k m : ℕ)
    (event : ProperFormula n k m → Prop) : ℝ :=
  (Fintype.card { F : ProperFormula n k m // event F } : ℝ) /
    (Fintype.card (ProperFormula n k m) : ℝ)

/-- The counting probability that an ordered proper-clause formula is satisfiable. -/
noncomputable def properSatProb (n k m : ℕ) : ℝ :=
  formulaProbability n k m (FormulaSatisfiable n k m)

open Classical in
/-- **Proper-clause satisfiability probability.** Optional-sign proper clauses correspond to
signed supports. Their ordered formulas carry the counting probability, equal to `1` for
zero clauses and `0` for positive length when `n < k`. When `k ≤ n`, every event has the law
of independent uniform supports and independent fair signs. At `k = 3`, extending absent
signs by `false` gives the canonical formula bijection, preserves satisfaction, and yields
the canonical `satProb`. No global assumption `k ≤ n` is imposed.

Sources: ATLAS, "Proper-clause satisfiability probability";
[FixedClauseThreshold.lean, lines 20–40](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/FixedClauseThreshold.lean#L20-L40);
[SATComputability.lean, lines 7–26](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SATComputability.lean#L7-L26);
and `CSLibExt.Combinatorics.RandomThreeSat.clauseEquiv` and `satProb`.
The result is recorded as a proposition; its proof is requested. -/
theorem_wanted properClauseSatisfiabilityProbability_wanted (n : ℕ) :
    ∃ e : (k : ℕ) → ProperClause n k ≃ SignedClause n k,
      (∀ (k : ℕ) (c : ProperClause n k) (i : Fin n),
        c.val i = if h : i ∈ (e k c).1.val then some ((e k c).2 ⟨i, h⟩) else none) ∧
      (∀ k : ℕ, properSatProb n k 0 = 1) ∧
      (∀ (k m : ℕ), 0 < m → n < k → properSatProb n k m = 0) ∧
      (∀ (k m : ℕ), k ≤ n → ∀ event : ProperFormula n k m → Prop,
        formulaProbability n k m event =
          ∑ F : Fin m → SignedClause n k,
            if event (fun j : Fin m => (e k).symm (F j)) then
              ∏ j : Fin m, ((1 / (n.choose k : ℝ)) *
                ∏ _i : (F j).1.val, (1 / 2 : ℝ))
            else 0) ∧
      (∀ m : ℕ,
        let e₃ : ProperFormula n 3 m ≃ CSLibExt.Combinatorics.RandomThreeSat.Formula n m :=
          Equiv.piCongrRight (fun _j : Fin m =>
            (e 3).trans (CSLibExt.Combinatorics.RandomThreeSat.clauseEquiv n).symm)
        (∀ (F : ProperFormula n 3 m) (j : Fin m),
          (e₃ F j).val.1 = support n (F j).val ∧
          ∀ i : Fin n, (e₃ F j).val.2 i = ((F j).val i).getD false) ∧
        (∀ (F : ProperFormula n 3 m) (a : Fin n → Bool) (j : Fin m),
          ClauseSatisfied n 3 a (F j) ↔
            CSLibExt.Combinatorics.RandomThreeSat.clauseSat a (e₃ F j)) ∧
        (∀ F : ProperFormula n 3 m, FormulaSatisfiable n 3 m F ↔
          CSLibExt.Combinatorics.RandomThreeSat.Satisfiable (e₃ F)) ∧
        properSatProb n 3 m = CSLibExt.Combinatorics.RandomThreeSat.satProb n m)

end MathlibExt.Combinatorics.ProperClauseSatisfiabilityProbabilityWanted

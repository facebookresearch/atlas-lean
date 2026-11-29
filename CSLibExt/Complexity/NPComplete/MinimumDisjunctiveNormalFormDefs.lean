/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM DISJUNCTIVE NORMAL FORM: definitions

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO9] MINIMUM
DISJUNCTIVE NORMAL FORM;
J. F. Gimpel, "A method of producing a Boolean function having an arbitrarily
prescribed prime implicant table", IEEE Transactions on Electronic Computers
EC-14 (1965), 485-488, doi:10.1109/PGEC.1965.264175;
E. Allender, L. Hellerstein, P. McCabe, T. Pitassi, and M. Saks, "Minimizing
disjunctive normal form formulas and AC⁰ circuits given a truth table", SIAM
Journal on Computing 38 (2008), 63-84, doi:10.1137/060664537.
-/
module

public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.KeyTheorems.KarpLubyDefs

/-!
# MINIMUM DISJUNCTIVE NORMAL FORM: definitions

These are the definitions that the `theorem_wanted` statement of
`WantedExt.Complexity.NPComplete.MinimumDisjunctiveNormalFormWanted` uses, moved here from that
module so that its proof can import them from `CSLibExt`.

INSTANCE: a set `U = {u₁, …, uₙ}` of variables, a set `A ⊆ {T, F}ⁿ` of truth assignments, and
a positive integer `K`. QUESTION: is there a disjunctive normal form expression `E` over `U`,
having no more than `K` disjuncts, which is true for precisely those truth assignments in `A`,
and no others?

Variables are `u₀, …, u_{n-1}`; a truth assignment is a list of `n` Booleans, and `A` is given
explicitly as a list of such lists (Allender et al. call this the `A` version, `Min-DNF(A)`). A
DNF expression is a list of disjuncts, each a list of literals `(x, b)` (`uₓ` if `b`, `¬uₓ`
otherwise); its truth value is the repository's existing DNF semantics
`MetaMathlibExt.Complexity.KeyTheorems.KarpLuby.dnfSat` (some disjunct has every literal
`(x, b)` with `σ x = b`), evaluated at `σ x = a.getD x false` for an assignment `a`.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [LO9] MINIMUM
DISJUNCTIVE NORMAL FORM;
J. F. Gimpel, "A method of producing a Boolean function having an arbitrarily
prescribed prime implicant table", IEEE Transactions on Electronic Computers
EC-14 (1965), 485-488, doi:10.1109/PGEC.1965.264175;
E. Allender, L. Hellerstein, P. McCabe, T. Pitassi, and M. Saks, "Minimizing
disjunctive normal form formulas and AC⁰ circuits given a truth table", SIAM
Journal on Computing 38 (2008), 63-84, doi:10.1137/060664537.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

/-- An instance: the number `n` of variables, the list of truth assignments `A`, and the bound
`K`. -/
abbrev MinimumDisjunctiveNormalFormInstance := ℕ × List (List Bool) × ℕ

/-- Well-formedness of an instance: every listed truth assignment has length `n`, and `K` is
positive. -/
def WellFormed (i : MinimumDisjunctiveNormalFormInstance) : Prop :=
  (∀ a ∈ i.2.1, a.length = i.1) ∧ 0 < i.2.2

/-- Some DNF expression over `u₀, …, u_{n-1}` with at most `K` disjuncts is, at every truth
assignment `a` of length `n`, true exactly when `a` is a listed row of `A`. Rows are compared
only at length `n`: rows of `A` of other lengths are never compared. -/
def MinimumDisjunctiveNormalFormFeasible (i : MinimumDisjunctiveNormalFormInstance) : Prop :=
  ∃ E : List (List (ℕ × Bool)), E.length ≤ i.2.2 ∧ (∀ t ∈ E, ∀ l ∈ t, l.1 < i.1) ∧
    ∀ a : List Bool, a.length = i.1 →
      (MetaMathlibExt.Complexity.KeyTheorems.KarpLuby.dnfSat (fun x => a.getD x false) E ↔
        a ∈ i.2.1)

open Classical in
/-- MINIMUM DISJUNCTIVE NORMAL FORM as a decision problem over bitstrings. -/
noncomputable def minimumDisjunctiveNormalFormDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := MinimumDisjunctiveNormalFormInstance) x with
  | some i => decide (WellFormed i ∧ MinimumDisjunctiveNormalFormFeasible i)
  | none => false

end MetaMathlibExt.Complexity.NPComplete.MinimumDisjunctiveNormalForm

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.List.Count
public import Mathlib.Data.List.Infix

@[expose] public section

namespace WantedExt.Biology.CommonSuperstringMultiplicitiesWanted

open MetaMathlibExt.BitstringEncoding (bitDecode)

/-- Input strings over the two-symbol alphabet `Bool`, followed by the multiplicities of
`false` and `true`. Each multiplicity is a unary list of `true` entries, valued by its length. -/
abbrev CSMInstance := List (List Bool) × List Bool × List Bool

/-- Both multiplicities are well-formed unary numbers; the empty list represents zero. -/
def WellFormed (i : CSMInstance) : Prop :=
  (∀ b ∈ i.2.1, b = true) ∧ ∀ b ∈ i.2.2, b = true

/-- A common superstring contains every input string contiguously and has exactly the
specified number of occurrences of each of the two symbols. -/
def CSMFeasible (i : CSMInstance) : Prop :=
  ∃ s : List Bool, (∀ t ∈ i.1, t <:+: s) ∧
    s.count false = i.2.1.length ∧ s.count true = i.2.2.length

open Classical in
/-- CSM under the canonical list/product bitstring encoding. Undecodable inputs and malformed
unary multiplicities are rejected. -/
noncomputable def commonSuperstringMultiplicitiesDec : Cslib.Complexity.DecisionProblem := fun x =>
  match bitDecode (α := CSMInstance) x with
  | some i => decide (WellFormed i ∧ CSMFeasible i)
  | none => false

/-- **Common Superstring with Multiplicities is NP-hard already over a two-symbol alphabet.**
The input strings and witness are lists over `Bool`; both nonnegative multiplicities are
encoded in unary. Feasibility requires contiguous containment of every input string and exact
occurrence counts for both symbols. Hardness uses polynomial-time many-one reductions from
every language in canonical NP.

Source: E. Kapun and F. Tsarev, "De Bruijn superwalk with multiplicities problem is NP-hard",
BMC Bioinformatics 14 (Suppl 5) (2013), S7, Theorem 1,
https://doi.org/10.1186/1471-2105-14-S5-S7. -/
theorem_wanted commonSuperstringMultiplicities_npHard :
  Cslib.Complexity.NPHard commonSuperstringMultiplicitiesDec

end WantedExt.Biology.CommonSuperstringMultiplicitiesWanted

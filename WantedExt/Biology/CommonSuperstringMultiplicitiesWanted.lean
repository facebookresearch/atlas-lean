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
`false` and `true`. Each multiplicity is a list of Booleans, read as a unary number by its
length; well-formed instances use only `true` entries. -/
abbrev CSMInstance := List (List Bool) × List Bool × List Bool

/-- Every entry of both multiplicity lists is `true`, so each list is a unary number; the empty
list represents zero. -/
def WellFormed (i : CSMInstance) : Prop :=
  (∀ b ∈ i.2.1, b = true) ∧ ∀ b ∈ i.2.2, b = true

/-- An instance is feasible when some string over `Bool` contains every input string
contiguously, with as many `false` and `true` entries as the two multiplicity lists have
entries. -/
def CSMFeasible (i : CSMInstance) : Prop :=
  ∃ s : List Bool, (∀ t ∈ i.1, t <:+: s) ∧
    s.count false = i.2.1.length ∧ s.count true = i.2.2.length

open Classical in
/-- The Common Superstring with Multiplicities decision problem over `Bool`: it accepts a
bitstring exactly when the bitstring decodes, under the canonical list/product bitstring
encoding, to an instance that satisfies `WellFormed` and `CSMFeasible`. It rejects every other
bitstring. -/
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

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# LOBBYING IN MULTIPLE REFERENDA is NP-complete

Source:
R. Christian, M. Fellows, F. Rosamond, and A. Slinko, "On complexity of lobbying in multiple
referenda", Review of Economic Design 11(3) (2007), 217-224, doi:10.1007/s10058-007-0028-1
(OPTIMAL LOBBYING is W[2]-complete for the parameter `b`, hence NP-hard);
problem statement as restated by G. Erdélyi, H. Fernau, J. Goldsmith, N. Mattei, D. Raible,
and J. Rothe, "The complexity of probabilistic lobbying", arXiv:0906.4431 (Section 1.1,
OPTIMAL LOBBYING; Section 4.2: the W[2]-hardness "implies NP-hardness of OL").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Data.Fintype.Card

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

/-!
# LOBBYING IN MULTIPLE REFERENDA is NP-complete

OPTIMAL LOBBYING. INSTANCE: an `m × n` 0/1 matrix `E`, each row a voter and each column an issue
(entry `1` if the voter votes "yes" on the issue), a 0/1 target vector `Z` of length `n` (the
lobby's desired outcome), and a positive integer `b`. QUESTION: is there a choice of `b` rows of
`E` (`b` voters) that can be changed so that in each column of the resulting matrix a strict
majority vote yields the outcome targeted by the lobby?

Following the source, the lobby needs a strict majority for its target on every issue: more
than half of the `m` voters vote the targeted outcome (`m < 2 · #target`); a tie is a strict
majority for neither outcome. (`majorityOutcome` is the yes-majority outcome, which reads a tie
as "no"; feasibility does not use it.) The matrix is given by its rows, each a list of `n`
Booleans, so the instance lists all `m · n` entries; "a choice of `b` rows" presupposes
`b ≤ m`, which `WellFormed` records.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the rows of the matrix `E` (row `r` lists voter `r`'s votes on the issues),
the target vector `Z`, and the number `b` of voters to change. -/
abbrev LobbyingInMultipleReferendaInstance := List (List Bool) × List Bool × ℕ

/-- The voters of the instance, one per row. -/
abbrev Voter (i : LobbyingInMultipleReferendaInstance) : Type := Fin i.1.length

/-- The issues of the instance, one per entry of the target vector. -/
abbrev Issue (i : LobbyingInMultipleReferendaInstance) : Type := Fin i.2.1.length

/-- The entry `E[r][j]`: voter `r`'s vote on issue `j`. -/
def vote (i : LobbyingInMultipleReferendaInstance) (r : Voter i) (j : Issue i) : Bool :=
  (i.1.get r).getD j false

/-- The lobby's target outcome `Z[j]` on issue `j`. -/
def target (i : LobbyingInMultipleReferendaInstance) (j : Issue i) : Bool :=
  i.2.1.get j

/-- The strict majority outcome of issue `j` under the votes `F`: "yes" iff more than half of
the voters vote "yes". -/
def majorityOutcome {m n : ℕ} (F : Fin m → Fin n → Bool) (j : Fin n) : Bool :=
  decide (m < 2 * (Finset.univ.filter fun r => F r j = true).card)

/-- Well-formedness of an instance: every row has one entry per issue, and `0 < b ≤ m`. -/
def WellFormed (i : LobbyingInMultipleReferendaInstance) : Prop :=
  (∀ row ∈ i.1, row.length = i.2.1.length) ∧ 0 < i.2.2 ∧ i.2.2 ≤ i.1.length

/-- Some choice of `b` rows can be changed so that every issue has a strict majority for the
target: a set `S` of `b` voters and new votes `F` agreeing with `E` outside `S` such that, on
every issue `j`, more than half of the voters vote `Z[j]`. A tie is not a strict majority for
either outcome. -/
def LobbyingInMultipleReferendaFeasible (i : LobbyingInMultipleReferendaInstance) : Prop :=
  ∃ S : Finset (Voter i), S.card = i.2.2 ∧
    ∃ F : Voter i → Issue i → Bool, (∀ r, r ∉ S → ∀ j, F r j = vote i r j) ∧
      ∀ j, i.1.length < 2 * (Finset.univ.filter fun r => F r j = target i j).card

open Classical in
/-- LOBBYING IN MULTIPLE REFERENDA as a decision problem over bitstrings. -/
noncomputable def lobbyingInMultipleReferendaDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := LobbyingInMultipleReferendaInstance) x with
  | some i => decide (WellFormed i ∧ LobbyingInMultipleReferendaFeasible i)
  | none => false

/-- **LOBBYING IN MULTIPLE REFERENDA belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted lobbyingInMultipleReferenda_mem_NP :
    lobbyingInMultipleReferendaDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to LOBBYING IN MULTIPLE REFERENDA.** The reduction is polynomial-time and
preserves the decision on every bit string.

For the underlying NP-hardness result: Christian, Fellows, Rosamond, and Slinko (2007); Erdélyi,
Fernau, Goldsmith, Mattei, Raible, and Rothe (arXiv:0906.4431). -/
public theorem_wanted satDec_polyManyOneRed_lobbyingInMultipleReferenda :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec lobbyingInMultipleReferendaDec

end MetaMathlibExt.Complexity.NPComplete.LobbyingInMultipleReferenda

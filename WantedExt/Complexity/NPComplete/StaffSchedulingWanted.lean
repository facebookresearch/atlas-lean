/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# STAFF SCHEDULING is NP-complete

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [SS20] STAFF SCHEDULING
(reference: [Garey and Johnson, ----], unpublished; transformation from X3C), p. 243;
J. J. Bartholdi, J. B. Orlin and H. D. Ratliff, "Cyclic scheduling via integer programs with
circular ones", Operations Research 28 (1980), 1074-1085, doi:10.1287/opre.28.5.1074 (the
polynomial case of the comment).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.StaffScheduling

/-!
# STAFF SCHEDULING is NP-complete

INSTANCE: positive integers `m` and `k`, a collection `C` of `m`-tuples, each having `k` 1's and
`m - k` 0's (representing possible worker schedules), a "requirement" `m`-tuple `R` of
non-negative integers, and a number `n` of workers.
QUESTION: is there a schedule `f : C → ℤ₀⁺` such that `∑_{c ∈ C} f(c) ≤ n` and such that
`∑_{c ∈ C} f(c) · c ≥ R` (componentwise)?

Garey and Johnson record the NP-completeness as their own unpublished result, a transformation
from EXACT COVER BY 3-SETS; their comment adds that the problem is solvable in polynomial time
when every tuple of `C` has the cyclic one's property (Bartholdi, Orlin and Ratliff). The
reduction uses requirements in `{0, 1}`, so the problem is NP-complete in the strong sense.
Membership in NP: `f` is a certificate, and its values are at most `n`.

The collection `C` is a list of tuples, each a list of `m` Booleans (`true` for a 1); a tuple may
occur more than once in the collection. `k ≤ m` is stated separately, since an empty collection
would not enforce it. `R` is a list of `m` natural numbers. The schedule `f`
assigns a number of workers to each listed tuple. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: `m`, `k`, the tuples of `C` (lists of Booleans), the requirement tuple `R`,
and the number `n` of workers. -/
abbrev StaffSchedulingInstance := ℕ × ℕ × List (List Bool) × List ℕ × ℕ

/-- Well-formedness of an instance: `m` and `k` are positive, `k ≤ m` (an `m`-tuple has `k` 1's
and `m - k` 0's), every tuple of `C` has length `m` and exactly `k` entries `true`, and `R` has
length `m`. -/
def WellFormed (i : StaffSchedulingInstance) : Prop :=
  0 < i.1 ∧ 0 < i.2.1 ∧ i.2.1 ≤ i.1 ∧
    (∀ c ∈ i.2.2.1, c.length = i.1 ∧ c.count true = i.2.1) ∧ i.2.2.2.1.length = i.1

/-- Some `f` assigns at most `n` workers in total to the tuples of `C`, and for every position
`j < m` the tuples with a 1 at `j` get at least `R_j` workers. -/
def StaffSchedulingFeasible (i : StaffSchedulingInstance) : Prop :=
  ∃ f : Fin i.2.2.1.length → ℕ, (∑ c, f c) ≤ i.2.2.2.2 ∧
    ∀ j < i.1, i.2.2.2.1.getD j 0 ≤
      ∑ c, f c * (if (i.2.2.1.get c).getD j false then 1 else 0)

open Classical in
/-- STAFF SCHEDULING as a decision problem over bitstrings. -/
noncomputable def staffSchedulingDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := StaffSchedulingInstance) x with
  | some i => decide (WellFormed i ∧ StaffSchedulingFeasible i)
  | none => false

/-- **STAFF SCHEDULING belongs to NP.** A yes-instance has a polynomially bounded certificate
checkable in polynomial time. -/
public theorem_wanted staffScheduling_mem_NP :
    staffSchedulingDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to STAFF SCHEDULING.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Garey and Johnson (1979), [SS20] (Garey and Johnson,
unpublished). -/
public theorem_wanted satDec_polyManyOneRed_staffScheduling :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec staffSchedulingDec

end MetaMathlibExt.Complexity.NPComplete.StaffScheduling

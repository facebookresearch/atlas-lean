/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PLURALITY-WEIGHTED-$BRIBERY is NP-complete

Source:
P. Faliszewski, E. Hemaspaandra and L. A. Hemaspaandra, "How hard is bribery in elections?",
Journal of Artificial Intelligence Research 35 (2009), 485-532, doi:10.1613/jair.2676
(arXiv:cs/0608081), Section 2.2 (the problem plurality-weighted-$bribery, nonunique-winner model)
and Theorem 3.2 (it is NP-complete, even for two candidates).
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Fintype.Basic

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery

/-!
# PLURALITY-WEIGHTED-$BRIBERY is NP-complete

INSTANCE: a set `C` of candidates, a collection `V` of voters specified via their preference
lists `prefs₁, …, prefsₙ`, their nonnegative integer weights `w₁, …, wₙ` and their nonnegative
integer prices `π₁, …, πₙ`, a distinguished candidate `p ∈ C`, and a nonnegative integer `k` (the
budget). QUESTION: is there a set `B ⊆ {1, …, n}` with `∑_{i ∈ B} πᵢ ≤ k` and a way to bribe the
voters in `B` (replace their preference lists by arbitrary ones) such that `p` becomes a plurality
winner?

In weighted plurality a candidate's score is the total weight of the voters who rank it first,
and the winners are the candidates of maximum score (the nonunique-winner model, the source's
default). Candidates are `0, …, m - 1`; each preference list is a permutation of them (every
candidate exactly once and no other label), most preferred first; voters are the list positions
`Fin n`. Binary encoding of all numbers (Faliszewski, Hemaspaandra and Hemaspaandra give a
pseudo-polynomial algorithm).

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the number of candidates `m`, the distinguished candidate `p`, the voters
`(prefs, weight, price)`, and the budget `k`. -/
abbrev PluralityWeightedPricedBriberyInstance := ℕ × ℕ × List (List ℕ × ℕ × ℕ) × ℕ

/-- The voters of the instance, `Fin n` for `n` listed voters. -/
abbrev Voter (i : PluralityWeightedPricedBriberyInstance) : Type := Fin i.2.2.1.length

/-- The weighted plurality score of candidate `a` when voter `v` casts the preference list
`P v`: the total weight of the voters ranking `a` first. -/
def weightedScore (i : PluralityWeightedPricedBriberyInstance) (P : Voter i → List ℕ) (a : ℕ) :
    ℕ :=
  ∑ v, if (P v).head? = some a then (i.2.2.1.get v).2.1 else 0

/-- Well-formedness of an instance: `p` is a candidate, and every voter's preference list is a
permutation of `0, …, m - 1` (`List.Perm` of `List.range m`): it lists every candidate exactly
once and no other label. -/
def WellFormed (i : PluralityWeightedPricedBriberyInstance) : Prop :=
  i.2.1 < i.1 ∧ ∀ v ∈ i.2.2.1, v.1.Perm (List.range i.1)

/-- Some set `B` of voters of total price at most `k` can be bribed to cast preference lists
`P` (any permutation of the candidates for `B`, unchanged outside `B`) under which `p` has
maximum weighted plurality
score. -/
def PluralityWeightedPricedBriberyFeasible (i : PluralityWeightedPricedBriberyInstance) : Prop :=
  ∃ B : Finset (Voter i), ∑ v ∈ B, (i.2.2.1.get v).2.2 ≤ i.2.2.2 ∧
    ∃ P : Voter i → List ℕ, (∀ v, (P v).Perm (List.range i.1)) ∧
      (∀ v, v ∉ B → P v = (i.2.2.1.get v).1) ∧
      ∀ a < i.1, weightedScore i P a ≤ weightedScore i P i.2.1

open Classical in
/-- PLURALITY-WEIGHTED-$BRIBERY as a decision problem over bitstrings. -/
noncomputable def pluralityWeightedPricedBriberyDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PluralityWeightedPricedBriberyInstance) x with
  | some i => decide (WellFormed i ∧ PluralityWeightedPricedBriberyFeasible i)
  | none => false

/-- **PLURALITY-WEIGHTED-$BRIBERY belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem_wanted pluralityWeightedPricedBribery_mem_NP :
    pluralityWeightedPricedBriberyDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PLURALITY-WEIGHTED-$BRIBERY.** The reduction is polynomial-time and preserves
the decision on every bit string.

For the underlying NP-hardness result: Faliszewski, Hemaspaandra and Hemaspaandra (2009), Theorem
3.2. -/
public theorem_wanted satDec_polyManyOneRed_pluralityWeightedPricedBribery :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec pluralityWeightedPricedBriberyDec

end MetaMathlibExt.Complexity.NPComplete.PluralityWeightedPricedBribery

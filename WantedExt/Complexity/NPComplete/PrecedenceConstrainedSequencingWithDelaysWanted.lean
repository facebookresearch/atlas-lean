/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS is NP-complete

Source:
P. Crescenzi and V. Kann (eds.), *A compendium of NP optimization problems*, problem
MINIMUM PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS (decision version);
D. Bernstein, M. Rodeh and I. Gertner, "Approximation algorithms for scheduling arithmetic
expressions on pipelined machines", J. Algorithms 10 (1989), 120-139,
doi:10.1016/0196-6774(89)90027-8 (the problem);
J. Y.-T. Leung, O. Vornberger and J. D. Witthoff, "On some variants of the bandwidth
minimization problem", SIAM J. Comput. 13 (1984), 650-667, doi:10.1137/0213040 (the case of
equal delays, `1|prec(l); pᵢ = 1|C_max`, recorded as strongly NP-hard by P. Brucker and
S. Knust, *Complexity results for scheduling problems*, class "Single machine problems with
non-negative time-lags").
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Logic.Relation
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity
public import CSLibExt.Complexity.NPComplete.SequencingToMinimizeWeightedTardinessDefs

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

open SequencingToMinimizeWeightedTardiness (IsOneProcessorSchedule)

/-!
# PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS is NP-complete

INSTANCE: a set `T` of tasks, a directed acyclic graph `G = (T, E)` defining precedence
constraints for the tasks, a positive integer `D`, for each task an integer delay
`0 ≤ d(t) ≤ D`, and a positive integer `K`.
QUESTION: is there a one-processor schedule for `T` that obeys the precedence constraints and
the delays, that is, an injective function `S : T → ℤ⁺` such that `S(tⱼ) - S(tᵢ) > d(tᵢ)` for
each edge `⟨tᵢ, tⱼ⟩ ∈ E`, with finish time `max_{t ∈ T} S(t) ≤ K`?

The tasks are `0, ..., n - 1`, one listed delay per task, and the edges are listed pairs
`(i, j)`, required to form an acyclic relation (no task reaches itself along edges). Start times
are written `S(t) = σ(t) + 1` with `σ : T → ℕ`; injectivity of `S` is the one-processor
condition for unit-time tasks (`IsOneProcessorSchedule` with all lengths `1`, reused from
`SequencingToMinimizeWeightedTardinessDefs`), the delay constraint reads
`σ(tᵢ) + d(tᵢ) < σ(tⱼ)`, and the finish time bound reads `σ(t) + 1 ≤ K`. With all delays equal
to one value `l` the problem is `1|prec(l); pᵢ = 1|C_max`
(`PrecedenceTimeLagMakespanWanted`), which gives NP-hardness. Binary encoding of all numbers.

Encoding: the instance is decoded from a bitstring with the repository's
canonical `MetaMathlibExt.BitstringEncoding`. Undecodable bitstrings, and
bitstrings decoding to malformed instances, are no-instances.

NP-completeness is stated in the same form as the proved results in
`CSLibExt.Computability.Complexity.Karp`: membership in
`MetaMathlibExt.ComplexityTheory.NP`, plus a polynomial-time many-one
reduction from every language in `NP`
(`Cslib.CookLevin.PolyManyOneRed`).
-/

/-- An instance: the delays `[d(t₀), …, d(t_{n-1})]` of the tasks, the edges `(i, j)` of the
precedence graph, the bound `D` and the bound `K`. -/
abbrev PrecedenceConstrainedSequencingWithDelaysInstance := List ℕ × List (ℕ × ℕ) × ℕ × ℕ

/-- The tasks of the instance, `Fin n` for `n` listed delays. -/
abbrev Task (i : PrecedenceConstrainedSequencingWithDelaysInstance) : Type := Fin i.1.length

/-- The edge relation of the precedence graph: `t → t'` when the pair `(t, t')` is listed. -/
def Edge (i : PrecedenceConstrainedSequencingWithDelaysInstance) (t t' : Task i) : Prop :=
  ((t : ℕ), (t' : ℕ)) ∈ i.2.1

/-- The delay `d(t)` of task `t`. -/
def delay (i : PrecedenceConstrainedSequencingWithDelaysInstance) (t : Task i) : ℕ :=
  i.1.get t

/-- Well-formedness of an instance: every listed edge joins two tasks, the edge relation is
acyclic, `D` is positive, every delay is at most `D`, and `K` is positive. -/
def WellFormed (i : PrecedenceConstrainedSequencingWithDelaysInstance) : Prop :=
  (∀ e ∈ i.2.1, e.1 < i.1.length ∧ e.2 < i.1.length) ∧
    (∀ t : Task i, ¬ Relation.TransGen (Edge i) t t) ∧
    0 < i.2.2.1 ∧ (∀ d ∈ i.1, d ≤ i.2.2.1) ∧ 0 < i.2.2.2

/-- Some one-processor schedule of the unit-time tasks (start times `S(t) = σ(t) + 1`) obeys
every delay (`t → t'` implies `σ(t) + d(t) < σ(t')`) and has finish time at most `K`. -/
def PrecedenceConstrainedSequencingWithDelaysFeasible
    (i : PrecedenceConstrainedSequencingWithDelaysInstance) : Prop :=
  ∃ σ : Task i → ℕ, IsOneProcessorSchedule (fun _ => 1) σ ∧
    (∀ t t', Edge i t t' → σ t + delay i t < σ t') ∧ ∀ t, σ t + 1 ≤ i.2.2.2

open Classical in
/-- PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS as a decision problem over bitstrings. -/
noncomputable def precedenceConstrainedSequencingWithDelaysDec :
    MetaMathlibExt.ComplexityTheory.DecisionProblem := fun x =>
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := PrecedenceConstrainedSequencingWithDelaysInstance) x with
  | some i => decide (WellFormed i ∧ PrecedenceConstrainedSequencingWithDelaysFeasible i)
  | none => false

/-- **PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem_wanted precedenceConstrainedSequencingWithDelays_mem_NP :
    precedenceConstrainedSequencingWithDelaysDec ∈ Cslib.Complexity.NP

/-- **SAT reduces to PRECEDENCE CONSTRAINED SEQUENCING WITH DELAYS.** The reduction is
polynomial-time and preserves the decision on every bit string.

For the underlying NP-hardness result: Crescenzi and Kann, MINIMUM PRECEDENCE CONSTRAINED
SEQUENCING WITH DELAYS; Bernstein, Rodeh and Gertner (1989); Leung, Vornberger and Witthoff (1984)
for equal delays. -/
public theorem_wanted satDec_polyManyOneRed_precedenceConstrainedSequencingWithDelays :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec precedenceConstrainedSequencingWithDelaysDec

end MetaMathlibExt.Complexity.NPComplete.PrecedenceConstrainedSequencingWithDelays

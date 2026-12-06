/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Minimal complete atom-transfer pathway is NP-hard

A metabolic network has a finite set of reactions over metabolites, each metabolite
contributing distinct atom positions. Each reaction carries an atom mapping from
substrate atoms to product atoms. For a pathway (a set of reactions), the atom graph
joins all chosen mappings; a pathway transfers a source atom to a target atom along a
directed path, and the score `Z_O` is the fraction of target atoms reachable from the
sources. A pathway is complete when `Z_O = 1`. Pathways may branch: different targets
may be reached along different reaction chains.

*Find-Minimal-Pathway* asks for a pathway of minimum cardinality with score at least
`w` below a size budget; *Find-Branching-Pathways* lists all such pathways. The Lemma
states that Find-Minimal-Pathway is NP-hard already for complete pathways (`w = 1`)
with atom mappings that are matchings; the Corollary states that
Find-Branching-Pathways is NP-hard, since enumerating all solutions and taking the
smallest solves the optimization problem.

NP-hardness is `Cslib.Complexity.NPHard` of the decision version (is there a pathway
below the budget reaching the score threshold?) over the canonical bitstring encoding;
undecodable bitstrings are no-instances. Membership in NP is not claimed. The
enumeration problem is `CompleteMatchingEnumerationOutput`: on complete (`w = 1`)
matching instances it lists exactly the qualifying pathways, with a leading bit
recording whether any qualifies; `completeMatchingDec_eq_outputHead` proves that bit
equals the decision answer, and `enumerationHard_of_completeHard` transfers hardness
to any correct enumerator. The corollary is the matching-restricted complete
enumeration, the hard special case implying the general Find-Branching-Pathways claim.

## Modeling notes

Metabolites are not modeled separately: only distinct atom positions matter for the
graph. A reversible reaction is two reaction indices, one per direction. Finiteness is
explicit (reactions indexed by `Fin`, atoms below `n`, finite source/target sets).
Targets are nonempty (`WellFormed`), as the source's division by `|T|` requires. The
score threshold `w` is a rational `p / q` in `[0, 1]`; the Lemma uses `w = 1`.
Reachability counts paths of length zero, unlike the source's transfer score; the
hardness construction has disjoint sources and targets, so the convention is moot
there. Branching is modeled per target: each target needs its own source and path,
with no single shared chain.

## References

* E. Pitkänen, P. Jouhten and J. Rousu, *Inferring branching pathways in
  genome-scale metabolic networks*, BMC Systems Biology 3 (2009), 103, Methods
  (atom graph and `Z_O`), Computational Problems 1-2, Lemma 1, Corollary 1 and
  Lemma 2, https://doi.org/10.1186/1752-0509-3-103, PMCID PMC2791103.
-/

@[expose] public section

namespace WantedExt.Biology.MinimalCompleteAtomTransferPathwayWanted

open MetaMathlibExt.BitstringEncoding

/-- A directed atom step uses an edge of a chosen reaction's atom mapping. -/
def AtomStep {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (a b : Atom) : Prop :=
  ∃ r ∈ chosen, (a, b) ∈ maps r

/-- A target atom is transferred from the sources when some source reaches it along a
directed atom-graph path. Different targets may use different sources and paths. -/
def Transfers {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (sources : Finset Atom) (t : Atom) : Prop :=
  ∃ s ∈ sources, Relation.ReflTransGen (AtomStep maps chosen) s t

/-- The atoms reachable from the sources, `f_P(S)`. -/
def reachableSet {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (sources : Finset Atom) : Set Atom :=
  {t | Transfers maps chosen sources t}

/-- The covered targets `f_P(S) ∩ T`, each counted once. -/
noncomputable def coveredTargets {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (sources targets : Finset Atom) : Finset Atom := by
  classical
  exact targets.filter (Transfers maps chosen sources)

/-- The transfer score `Z_O` is at least `p / q`, expressed without division as
`p * |T| ≤ q * |f_P(S) ∩ T|`. The intended domain is `0 < q` and nonempty targets. -/
def ScoreAtLeast {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (sources targets : Finset Atom) (p q : ℕ) : Prop :=
  p * targets.card ≤ q * (coveredTargets maps chosen sources targets).card

/-- A pathway is complete when `Z_O = 1`, that is, every target is transferred. -/
def IsComplete {Atom React : Type*} (maps : React → List (Atom × Atom))
    (chosen : Finset React) (sources targets : Finset Atom) : Prop :=
  ScoreAtLeast maps chosen sources targets 1 1

/-- An atom mapping is a matching when its edges use pairwise distinct endpoints. -/
def IsAtomMatching {Atom : Type*} (edges : List (Atom × Atom)) : Prop :=
  (edges.flatMap fun (u, v) => [u, v]).Nodup

/-- Matching of an atom mapping is decidable over decidable atoms. -/
instance IsAtomMatching.decidable {Atom : Type*} [DecidableEq Atom]
    (edges : List (Atom × Atom)) : Decidable (IsAtomMatching edges) := by
  unfold IsAtomMatching
  infer_instance

/-- Atom count, reactions as indexed atom-mapping lists, sources, and targets. -/
abbrev PathwayInput := ℕ × List (List (ℕ × ℕ)) × List ℕ × List ℕ

/-- Well-formed inputs have a nonempty target list and only in-range atoms. -/
def WellFormed (g : PathwayInput) : Prop :=
  g.2.2.2 ≠ [] ∧ (∀ v ∈ g.2.2.1, v < g.1) ∧ (∀ v ∈ g.2.2.2, v < g.1) ∧
    ∀ rxn ∈ g.2.1, ∀ e ∈ rxn, e.1 < g.1 ∧ e.2 < g.1

/-- Every reaction's atom mapping is a matching. -/
def MappingsAreMatchings (g : PathwayInput) : Prop :=
  ∀ rxn ∈ g.2.1, IsAtomMatching rxn

/-- Well-formedness unfolds to its target, range, and edge conditions. -/
theorem wellFormed_iff (g : PathwayInput) : WellFormed g ↔
    g.2.2.2 ≠ [] ∧ (∀ v ∈ g.2.2.1, v < g.1) ∧ (∀ v ∈ g.2.2.2, v < g.1) ∧
      ∀ rxn ∈ g.2.1, ∀ e ∈ rxn, e.1 < g.1 ∧ e.2 < g.1 := by
  rw [WellFormed]

/-- The matching condition unfolds to per-reaction endpoint distinctness. -/
theorem mappingsAreMatchings_iff (g : PathwayInput) : MappingsAreMatchings g ↔
    ∀ rxn ∈ g.2.1, IsAtomMatching rxn := by
  rw [MappingsAreMatchings]

instance (g : PathwayInput) : Decidable (WellFormed g) :=
  decidable_of_iff _ (wellFormed_iff g).symm

instance (g : PathwayInput) : Decidable (MappingsAreMatchings g) :=
  decidable_of_iff _ (mappingsAreMatchings_iff g).symm

/-- Some pathway uses strictly fewer reactions than `budget` and reaches `p / q`. -/
def Feasible (g : PathwayInput) (budget p q : ℕ) : Prop :=
  ∃ choice : Finset (Fin g.2.1.length), choice.card < budget ∧
    ScoreAtLeast g.2.1.get choice g.2.2.1.toFinset g.2.2.2.toFinset p q

/-- The decision problem for complete (`w = 1`) matching-restricted pathways: the input
is well formed, every atom mapping is a matching, and some pathway below the budget
transfers every target. -/
noncomputable def completeMatchingDec : Cslib.Complexity.DecisionProblem := by
  classical
  exact fun input =>
    match bitDecode (α := PathwayInput × ℕ) input with
    | none => false
    | some (g, budget) => decide (WellFormed g ∧ MappingsAreMatchings g ∧ Feasible g budget 1 1)

/-- An indexed pathway qualifies when it uses strictly fewer reactions than the budget
and transfers every target. -/
def SelectionQualifies (g : PathwayInput) (budget : ℕ)
    (selection : Finset (Fin g.2.1.length)) : Prop :=
  selection.card < budget ∧
    ScoreAtLeast g.2.1.get selection g.2.2.1.toFinset g.2.2.2.toFinset 1 1

/-- The label list represents the selection of reaction indices, with no repeats. -/
def EncodesSelection {n : ℕ} (labels : List ℕ) (selection : Finset (Fin n)) : Prop :=
  labels.Nodup ∧ labels.toFinset = selection.image Fin.val

/-- A label list encoding a selection has one entry per selected reaction. -/
theorem EncodesSelection.length_eq_card {n : ℕ} {labels : List ℕ}
    {selection : Finset (Fin n)} (h : EncodesSelection labels selection) :
    labels.length = selection.card := by
  obtain ⟨hNodup, hLabels⟩ := h
  calc
    labels.length = labels.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
    _ = (selection.image Fin.val).card := congrArg Finset.card hLabels
    _ = selection.card := Finset.card_image_of_injective _ Fin.val_injective

/-- A correct complete-matching enumeration response lists exactly the qualifying
indexed pathways without repeating any selection. Its tag records whether that list
is nonempty; invalid inputs return the false tag alone. No ordering is required. -/
def CompleteMatchingEnumerationOutput (input output : List Bool) : Prop :=
  match bitDecode (α := PathwayInput × ℕ) input with
  | none => output = [false]
  | some (g, budget) =>
    (output = [false] ∧ ¬ (WellFormed g ∧ MappingsAreMatchings g)) ∨
    WellFormed g ∧ MappingsAreMatchings g ∧ ∃ answers : List (List ℕ),
      output = (!answers.isEmpty) :: bitEncode answers ∧
      answers.Pairwise (fun a b => a.toFinset ≠ b.toFinset) ∧
      (∀ labels ∈ answers, ∃ selection : Finset (Fin g.2.1.length),
        EncodesSelection labels selection ∧ SelectionQualifies g budget selection) ∧
      ∀ selection : Finset (Fin g.2.1.length), SelectionQualifies g budget selection →
        ∃ labels ∈ answers, EncodesSelection labels selection

/-- The tag of a correct complete-matching enumeration answer is the decision answer. -/
theorem completeMatchingDec_eq_outputHead {input output : List Bool}
    (h : CompleteMatchingEnumerationOutput input output) :
    completeMatchingDec input = output.headD false := by
  classical
  cases hdecode : bitDecode (α := PathwayInput × ℕ) input with
  | none =>
    simp only [CompleteMatchingEnumerationOutput, hdecode] at h
    simp [completeMatchingDec, hdecode, h]
  | some gb =>
    obtain ⟨g, budget⟩ := gb
    simp only [CompleteMatchingEnumerationOutput, hdecode] at h
    rcases h with ⟨hout, hbad⟩ | ⟨hw, hm, answers, hout, _, hsound, hcomplete⟩
    · have hn : ¬ (WellFormed g ∧ MappingsAreMatchings g ∧ Feasible g budget 1 1) :=
        fun ⟨hw, hm, _⟩ => hbad ⟨hw, hm⟩
      simp [completeMatchingDec, hdecode, hout, hn]
    · cases answers with
      | nil =>
        have hn : ¬ Feasible g budget 1 1 := by
          rintro ⟨selection, hqual⟩
          obtain ⟨labels, hmem, _⟩ := hcomplete selection hqual
          simp at hmem
        simp [completeMatchingDec, hdecode, hout, hw, hm, hn]
      | cons labels tail =>
        obtain ⟨selection, _, hqual⟩ := hsound labels (by simp)
        have hf : Feasible g budget 1 1 := ⟨selection, hqual⟩
        simp [completeMatchingDec, hdecode, hout, hw, hm, hf]

/-- Hardness of the complete-matching decision transfers to the leading bit of any
correct enumeration oracle. This is the enumeration-then-decide reduction behind the
corollary: a correct enumerator decides existence via its tag. -/
theorem enumerationHard_of_completeHard
    (hComplete : Cslib.Complexity.NPHard completeMatchingDec) :
    ∀ solve : List Bool → List Bool,
      (∀ input, CompleteMatchingEnumerationOutput input (solve input)) →
        Cslib.Complexity.NPHard (fun input => (solve input).headD false) := by
  intro solve hsolve
  have hEq : completeMatchingDec = fun input => (solve input).headD false :=
    funext fun input => completeMatchingDec_eq_outputHead (hsolve input)
  simpa only [hEq] using hComplete

/-- **Minimal complete atom-transfer pathway is NP-hard** (Lemma 1) and so is
enumerating all such pathways (Corollary 1). The decision version of
Find-Minimal-Pathway restricted to complete pathways (`w = 1`) with atom mappings
that are matchings (`completeMatchingDec`: well-formed input, matching mappings, and
a pathway with strictly fewer reactions than the budget transferring every target) is
NP-hard (`Cslib.Complexity.NPHard`): every decision problem in NP has a
polynomial-time many-one reduction to it. Moreover any correct enumerator for the
complete-matching instances (`CompleteMatchingEnumerationOutput`: the false tag alone
on invalid inputs, otherwise the tag plus the bitstring encoding of the list of
exactly the qualifying pathway label lists) has an NP-hard existence bit: the
decision problem reporting its tag is NP-hard. The enumeration-then-smallest argument
is `enumerationHard_of_completeHard` via `completeMatchingDec_eq_outputHead`.

Source: E. Pitkänen, P. Jouhten and J. Rousu, "Inferring branching pathways in
genome-scale metabolic networks", BMC Systems Biology 3 (2009) 103, Methods,
Computational Problems 1-2, Lemma 1, Corollary 1 and Lemma 2. -/
public theorem_wanted minimalCompleteAtomTransferPathway_npHard :
    Cslib.Complexity.NPHard completeMatchingDec ∧
      (∀ solve : List Bool → List Bool,
        (∀ input, CompleteMatchingEnumerationOutput input (solve input)) →
          Cslib.Complexity.NPHard (fun input => (solve input).headD false))

end WantedExt.Biology.MinimalCompleteAtomTransferPathwayWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Logic.Relation
public import MathlibExt.Computability.BinaryNatEncoding

/-!
# Reachability under a budget of edge groups

An input lists directed edges in separately indexed groups. Selecting a group makes all of its
edges available. A target is covered if it is reachable from any seed, including by a path of
length zero. The objective counts distinct covered targets, not paths or occurrences in the input.
The decision versions ask for a selection strictly below the given group budget. The output
specifications require a smallest complete selection or an exhaustive list of qualifying selections,
and the leading-bit lemmas relate those outputs to the decision versions.

## References

* E. Pitkänen, P. Jouhten, and J. Rousu, *Inferring branching pathways in genome-scale metabolic
  networks*, BMC Systems Biology 3 (2009), 103, Methods, Computational Problems 1–2, Lemma 1,
  and Corollary 1. This abstract graph model allows a path of length zero, unlike the source's
  transfer score. An overlapping seed and target can therefore be covered here without an edge.
  The cited hardness construction has disjoint seed and target sets, so this convention does
  not affect the hardness claims.
-/

public section

namespace CSLibExt.Complexity.NPComplete.AtomTransferPathway

open MetaMathlibExt.BitstringEncoding

/-- A usable directed edge belongs to a selected group. -/
def Step {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I) (u v : V) : Prop :=
  ∃ i ∈ chosen, (u, v) ∈ groups i

/-- A step is witnessed by a selected index and the corresponding ordered edge. -/
theorem step_iff {V I : Type*} {groups : I → List (V × V)} {chosen : Finset I}
    {u v : V} : Step groups chosen u v ↔ ∃ i ∈ chosen, (u, v) ∈ groups i := by
  rw [Step]

/-- A target is reachable from at least one seed by a finite directed path. -/
def Reaches {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    (seeds : Finset V) (v : V) : Prop :=
  ∃ s ∈ seeds, Relation.ReflTransGen (Step groups chosen) s v

/-- Membership in a selected group's list supplies a step in the directed graph. -/
theorem step_of_mem {V I : Type*} {groups : I → List (V × V)} {chosen : Finset I} {i : I}
    {u v : V} (hi : i ∈ chosen) (he : (u, v) ∈ groups i) : Step groups chosen u v :=
  ⟨i, hi, he⟩

/-- A seed is reachable without using an edge. -/
theorem reaches_seed {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    {seeds : Finset V} {s : V} (hs : s ∈ seeds) : Reaches groups chosen seeds s :=
  ⟨s, hs, .refl⟩

/-- A path to the tail of a usable edge extends to its head. -/
theorem reaches_step {V I : Type*} {groups : I → List (V × V)} {chosen : Finset I}
    {seeds : Finset V} {u v : V} (hu : Reaches groups chosen seeds u)
    (he : Step groups chosen u v) : Reaches groups chosen seeds v := by
  obtain ⟨s, hs, path⟩ := hu
  exact ⟨s, hs, path.tail he⟩

/-- Every vertex reachable from the seeds is in any edge-closed set containing the seeds. -/
theorem Reaches.mem_of_closed {V I : Type*} {groups : I → List (V × V)} {chosen : Finset I}
    {seeds : Finset V} {v : V} (h : Reaches groups chosen seeds v) {C : Set V}
    (hseed : ∀ s ∈ seeds, s ∈ C) (hstep : ∀ ⦃u v⦄, u ∈ C → Step groups chosen u v → v ∈ C) :
    v ∈ C := by
  obtain ⟨s, hs, hp⟩ := h
  induction hp with
  | refl => exact hseed s hs
  | tail _ he ih => exact hstep ih he

/-- When no group is selected, only the seeds are reachable. -/
theorem reaches_empty_iff {V I : Type*} (groups : I → List (V × V)) (seeds : Finset V) (v : V) :
    Reaches groups ∅ seeds v ↔ v ∈ seeds := by
  constructor
  · intro h
    apply h.mem_of_closed (C := (↑seeds : Set V)) (fun _ hs => hs)
    intro u w _ hstep
    obtain ⟨i, hi, _⟩ := step_iff.mp hstep
    exact (Finset.notMem_empty i hi).elim
  · exact reaches_seed groups ∅

/-- The covered targets, with each reachable target counted once. -/
noncomputable def covered {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    (seeds targets : Finset V) : Finset V := by
  classical
  exact targets.filter (Reaches groups chosen seeds)

/-- Coverage requires both target membership and directed reachability. -/
theorem mem_covered {V I : Type*} {groups : I → List (V × V)} {chosen : Finset I}
    {seeds targets : Finset V} {v : V} :
    v ∈ covered groups chosen seeds targets ↔ v ∈ targets ∧ Reaches groups chosen seeds v := by
  classical
  rw [covered, Finset.mem_filter]

/-- The coverage fraction is at least `p / q`, expressed without division.
The intended domain is `0 < q` and nonempty `targets`. -/
def CoversAtLeast {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    (seeds targets : Finset V) (p q : ℕ) : Prop :=
  p * targets.card ≤ q * (covered groups chosen seeds targets).card

/-- Fractional coverage compares the cross-multiplied target and covered cardinalities. -/
theorem coversAtLeast_iff {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    (seeds targets : Finset V) (p q : ℕ) :
    CoversAtLeast groups chosen seeds targets p q ↔
      p * targets.card ≤ q * (covered groups chosen seeds targets).card := by
  rw [CoversAtLeast]

/-- Threshold one is exactly complete target coverage, including when the target set is empty. -/
theorem coversAtLeast_one_iff {V I : Type*} (groups : I → List (V × V)) (chosen : Finset I)
    (seeds targets : Finset V) :
    CoversAtLeast groups chosen seeds targets 1 1 ↔
      ∀ v ∈ targets, Reaches groups chosen seeds v := by
  classical
  have hs : covered groups chosen seeds targets ⊆ targets := fun _ h => (mem_covered.mp h).1
  simp only [CoversAtLeast, one_mul]
  constructor
  · intro h v hv
    have he := Finset.eq_of_subset_of_card_le hs h
    exact (mem_covered.mp (he.symm ▸ hv)).2
  · intro h
    exact Finset.card_le_card (fun v hv => mem_covered.mpr ⟨hv, h v hv⟩)

/-- Vertex count, ordered list of indexed edge groups, seed list, and target list. -/
abbrev GraphInput := ℕ × List (List (ℕ × ℕ)) × List ℕ × List ℕ

/-- The finite graph uses only in-range vertices and has at least one target. -/
def WellFormed (g : GraphInput) : Prop :=
  g.2.2.2 ≠ [] ∧ (∀ v ∈ g.2.2.1, v < g.1) ∧ (∀ v ∈ g.2.2.2, v < g.1) ∧
    ∀ group ∈ g.2.1, ∀ e ∈ group, e.1 < g.1 ∧ e.2 < g.1

/-- Each group is a matching: its arcs use pairwise distinct endpoints. -/
def GroupsAreMatchings (g : GraphInput) : Prop :=
  ∀ group ∈ g.2.1, (group.flatMap fun (u, v) => [u, v]).Nodup

/-- A well-formed input has a nonempty target list and in-range vertex labels. -/
theorem wellFormed_iff (g : GraphInput) : WellFormed g ↔
    g.2.2.2 ≠ [] ∧ (∀ v ∈ g.2.2.1, v < g.1) ∧ (∀ v ∈ g.2.2.2, v < g.1) ∧
      ∀ group ∈ g.2.1, ∀ e ∈ group, e.1 < g.1 ∧ e.2 < g.1 := by
  rw [WellFormed]

/-- The matching condition is equivalent to having no repeated endpoints in each group. -/
theorem groupsAreMatchings_iff (g : GraphInput) : GroupsAreMatchings g ↔
    ∀ group ∈ g.2.1, (group.flatMap fun (u, v) => [u, v]).Nodup := by
  rw [GroupsAreMatchings]

instance (g : GraphInput) : Decidable (WellFormed g) :=
  decidable_of_iff _ (wellFormed_iff g).symm

instance (g : GraphInput) : Decidable (GroupsAreMatchings g) :=
  decidable_of_iff _ (groupsAreMatchings_iff g).symm

/-- Some selection has cardinality strictly less than `budget` and reaches the threshold. -/
def Feasible (g : GraphInput) (budget p q : ℕ) : Prop :=
  ∃ choice : Finset (Fin g.2.1.length), choice.card < budget ∧
    CoversAtLeast g.2.1.get choice g.2.2.1.toFinset g.2.2.2.toFinset p q

/-- A witness is a set of group indices, so equal edge lists still have distinct indices. -/
theorem feasible_iff (g : GraphInput) (budget p q : ℕ) :
    Feasible g budget p q ↔ ∃ choice : Finset (Fin g.2.1.length), choice.card < budget ∧
      CoversAtLeast g.2.1.get choice g.2.2.1.toFinset g.2.2.2.toFinset p q := by
  rw [Feasible]

/-- The decision problem for complete coverage, restricted to groups that are matchings. -/
noncomputable def completeMatchingDec : Cslib.Complexity.DecisionProblem := by
  classical
  exact fun input =>
    match bitDecode (α := GraphInput × ℕ) input with
    | none => false
    | some (g, budget) => decide (WellFormed g ∧ GroupsAreMatchings g ∧ Feasible g budget 1 1)

/-- The decision problem for threshold coverage, with a rational threshold in `[0, 1]`. -/
noncomputable def thresholdDec : Cslib.Complexity.DecisionProblem := by
  classical
  exact fun input =>
    match bitDecode (α := GraphInput × ℕ × ℕ × ℕ) input with
    | none => false
    | some (g, budget, p, q) => decide (WellFormed g ∧ 0 < q ∧ p ≤ q ∧ Feasible g budget p q)

/-- An encoded graph and budget are accepted exactly when the graph is well formed, every group
is a matching, and a selection strictly below budget reaches every target. -/
theorem completeMatchingDec_bitEncode_iff (g : GraphInput) (budget : ℕ) :
    completeMatchingDec (bitEncode (g, budget)) = true ↔
      WellFormed g ∧ GroupsAreMatchings g ∧ Feasible g budget 1 1 := by
  classical
  rw [completeMatchingDec, bitDecode_bitEncode]
  simp

/-- An encoded threshold instance is accepted exactly when it is valid and feasible. -/
theorem thresholdDec_bitEncode_iff (g : GraphInput) (budget p q : ℕ) :
    thresholdDec (bitEncode (g, budget, p, q)) = true ↔
      WellFormed g ∧ 0 < q ∧ p ≤ q ∧ Feasible g budget p q := by
  classical
  rw [thresholdDec, bitDecode_bitEncode]
  simp

/-- An indexed selection qualifies when it covers the required fraction of targets and uses
strictly fewer groups than the budget. -/
@[expose] def SelectionQualifies (g : GraphInput) (budget p q : ℕ)
    (selection : Finset (Fin g.2.1.length)) : Prop :=
  selection.card < budget ∧
    CoversAtLeast g.2.1.get selection g.2.2.1.toFinset g.2.2.2.toFinset p q

/-- The label list represents the selection of group indices, with no repeated labels. -/
def EncodesSelection {n : ℕ} (labels : List ℕ) (selection : Finset (Fin n)) : Prop :=
  labels.Nodup ∧ labels.toFinset = selection.image Fin.val

/-- A label list that encodes a selection has exactly one entry per selected group. -/
theorem EncodesSelection.length_eq_card {n : ℕ} {labels : List ℕ}
    {selection : Finset (Fin n)} (h : EncodesSelection labels selection) :
    labels.length = selection.card := by
  obtain ⟨hNodup, hLabels⟩ := h
  calc
    labels.length = labels.toFinset.card := (List.toFinset_card_of_nodup hNodup).symm
    _ = (selection.image Fin.val).card := congrArg Finset.card hLabels
    _ = selection.card := Finset.card_image_of_injective _ Fin.val_injective

/-- A correct complete-coverage optimization response returns a minimum-cardinality qualifying
selection from a well-formed graph of matching groups. The false tag occurs exactly when no
selection is accepted (including malformed inputs); otherwise the true tag precedes the chosen
index list. This is an output specification, not an optimization procedure. -/
@[expose] def CompleteMatchingOutput (input output : List Bool) : Prop :=
  match bitDecode (α := GraphInput × ℕ) input with
  | none => output = [false]
  | some (g, budget) =>
    (output = [false] ∧ ¬ (WellFormed g ∧ GroupsAreMatchings g ∧ Feasible g budget 1 1)) ∨
    ∃ (labels : List ℕ) (selection : Finset (Fin g.2.1.length)),
      output = true :: bitEncode labels ∧ WellFormed g ∧ GroupsAreMatchings g ∧
      EncodesSelection labels selection ∧ SelectionQualifies g budget 1 1 selection ∧
      ∀ alternative : Finset (Fin g.2.1.length),
        SelectionQualifies g budget 1 1 alternative → selection.card ≤ alternative.card

/-- A correct threshold enumeration response lists exactly the qualifying indexed selections
without repeating any selection. Its tag records whether that list is nonempty; invalid inputs
return the false tag alone. No ordering among selections is required. -/
@[expose] def ThresholdEnumerationOutput (input output : List Bool) : Prop :=
  match bitDecode (α := GraphInput × ℕ × ℕ × ℕ) input with
  | none => output = [false]
  | some (g, budget, p, q) =>
    (output = [false] ∧ ¬ (WellFormed g ∧ 0 < q ∧ p ≤ q)) ∨
    WellFormed g ∧ 0 < q ∧ p ≤ q ∧ ∃ answers : List (List ℕ),
      output = (!answers.isEmpty) :: bitEncode answers ∧
      answers.Pairwise (fun a b => a.toFinset ≠ b.toFinset) ∧
      (∀ labels ∈ answers, ∃ selection : Finset (Fin g.2.1.length),
        EncodesSelection labels selection ∧ SelectionQualifies g budget p q selection) ∧
      ∀ selection : Finset (Fin g.2.1.length), SelectionQualifies g budget p q selection →
        ∃ labels ∈ answers, EncodesSelection labels selection

/-- The tag of a correct minimum-complete-selection answer is the decision answer. -/
theorem completeMatchingDec_eq_outputHead {input output : List Bool}
    (h : CompleteMatchingOutput input output) :
    completeMatchingDec input = output.headD false := by
  classical
  cases hdecode : bitDecode (α := GraphInput × ℕ) input with
  | none =>
    simp only [CompleteMatchingOutput, hdecode] at h
    simp [completeMatchingDec, hdecode, h]
  | some gb =>
    obtain ⟨g, budget⟩ := gb
    simp only [CompleteMatchingOutput, hdecode] at h
    rcases h with ⟨hout, hnone⟩ | ⟨_, s, hout, hw, hm, _, hqual, _⟩
    · simp [completeMatchingDec, hdecode, hout, hnone]
    · have hf : Feasible g budget 1 1 := ⟨s, hqual⟩
      simp [completeMatchingDec, hdecode, hout, hw, hm, hf]

/-- The tag of a correct full enumeration answer is the threshold decision answer. -/
theorem thresholdDec_eq_outputHead {input output : List Bool}
    (h : ThresholdEnumerationOutput input output) :
    thresholdDec input = output.headD false := by
  classical
  cases hdecode : bitDecode (α := GraphInput × ℕ × ℕ × ℕ) input with
  | none =>
    simp only [ThresholdEnumerationOutput, hdecode] at h
    simp [thresholdDec, hdecode, h]
  | some gb =>
    obtain ⟨g, budget, p, q⟩ := gb
    simp only [ThresholdEnumerationOutput, hdecode] at h
    rcases h with ⟨hout, hbad⟩ | ⟨hw, hq, hpq, answers, hout, _, hsound, hcomplete⟩
    · have hn : ¬ (WellFormed g ∧ 0 < q ∧ p ≤ q ∧ Feasible g budget p q) :=
        fun ⟨hw, hq, hpq, _⟩ => hbad ⟨hw, hq, hpq⟩
      simp [thresholdDec, hdecode, hout, hn]
    · cases answers with
      | nil =>
        have hn : ¬ Feasible g budget p q := by
          rintro ⟨selection, hqual⟩
          obtain ⟨labels, hmem, _⟩ := hcomplete selection hqual
          simp at hmem
        simp [thresholdDec, hdecode, hout, hw, hq, hpq, hn]
      | cons labels tail =>
        obtain ⟨selection, _, hqual⟩ := hsound labels (by simp)
        have hf : Feasible g budget p q := ⟨selection, hqual⟩
        simp [thresholdDec, hdecode, hout, hw, hq, hpq, hf]

/-- Hardness of each decision language transfers to the leading bit of any correct
full-output oracle for its corresponding output contract. This does not add a separate
hardness assumption about computing a minimum selection or a complete enumeration. -/
theorem groupedEdgeOutputProblems_npHard
    (hComplete : Cslib.Complexity.NPHard completeMatchingDec)
    (hThreshold : Cslib.Complexity.NPHard thresholdDec) :
    (∀ solve : List Bool → List Bool,
      (∀ input, CompleteMatchingOutput input (solve input)) →
        Cslib.Complexity.NPHard (fun input => (solve input).headD false)) ∧
    (∀ solve : List Bool → List Bool,
      (∀ input, ThresholdEnumerationOutput input (solve input)) →
        Cslib.Complexity.NPHard (fun input => (solve input).headD false)) := by
  constructor
  · intro solve hsolve
    have hEq : completeMatchingDec = fun input => (solve input).headD false :=
      funext fun input => completeMatchingDec_eq_outputHead (hsolve input)
    simpa only [hEq] using hComplete
  · intro solve hsolve
    have hEq : thresholdDec = fun input => (solve input).headD false :=
      funext fun input => thresholdDec_eq_outputHead (hsolve input)
    simpa only [hEq] using hThreshold

end CSLibExt.Complexity.NPComplete.AtomTransferPathway

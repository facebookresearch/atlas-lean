/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.UniformOn

/-!
# A permutation null for co-occurrence in measured copy-number profiles

Zack et al., *Pan-cancer patterns of somatic copy number alteration*, Nature Genetics 45
(2013), 1134–1140, Online Methods §7, “Correlation analysis” (doi:10.1038/ng.2760).

A chromosome labels a block of columns of the observed sample-by-marker table. The same
permutation of sample labels is used for the whole block. Initial randomization respects both
lineage and sub-lineage; subsequent proposals exchange labels within a lineage. Use a constant
sub-lineage when only lineage is recorded. This preserves marker marginals within a lineage,
but can change cross-chromosome co-occurrences. Swaps use the two **signed** sums in the displayed
formula of §7, not absolute deviations. Its raw acceptance weight `1 - E` can fall outside
`[0,1]`. The null below reports such a draw as undefined rather than silently clipping it,
rejecting it, or assuming a stationary distribution.
-/

@[expose] public section

namespace Domains.Biology.CancerGenomics.CopyNumberPermutation

/-- The two counted calls. A table entry of `none` means neither event was called. -/
inductive Event | amplification | deletion deriving DecidableEq

variable {S C M L : Type*}

/-- One stratum-preserving permutation of the sample labels per chromosome. -/
abbrev Assignment (C : Type*) {S L : Type*} (stratum : S → L) :=
  C → {e : Equiv.Perm S // ∀ j, stratum (e j) = stratum j}

/-- Reindex the samples, not the markers, of a measured table `x`. -/
def reassign {stratum : S → L} (chr : M → C) (x : S → M → Option Event)
    (σ : Assignment C stratum) (j : S) (m : M) : Option Event :=
  x ((σ (chr m)).val j) m

/-- Every event count at a fixed marker is unchanged even within a single stratum. -/
theorem marginal_reassign [Fintype S] [DecidableEq L] (stratum : S → L) (chr : M → C)
    (x : S → M → Option Event) (σ : Assignment C stratum) (l : L) (m : M) (k : Event) :
    (∑ j, if stratum j = l ∧ reassign chr x σ j m = some k then 1 else 0) =
      ∑ j, if stratum j = l ∧ x j m = some k then (1 : ℕ) else 0 := by
  let f := fun j => if stratum j = l ∧ x j m = some k then (1 : ℕ) else 0
  refine Eq.trans (Finset.sum_congr rfl (g := fun j => f ((σ (chr m)).val j)) ?_)
    (Equiv.sum_comp (σ (chr m)).val f)
  intro j _
  by_cases h : stratum j = l <;> simp [f, reassign, (σ (chr m)).property, h]

/-- Swap two sample labels on just one chromosome of an assignment. A swap is a proposal on
observations: it neither moves a marker nor splits a chromosome profile. -/
def swapOn [DecidableEq C] [DecidableEq S] {stratum : S → L} (σ : Assignment C stratum)
    (c : C) (a b : S) (hab : stratum a = stratum b) : Assignment C stratum := fun d =>
  if d = c then
    ⟨(Equiv.swap a b).trans (σ d).val, by
      intro j
      rw [Equiv.trans_apply, (σ d).property]
      by_cases ha : j = a
      · simpa [ha] using hab.symm
      by_cases hb : j = b
      · simpa [hb] using hab
      · rw [Equiv.swap_apply_of_ne_of_ne ha hb]⟩
  else σ d

/-- Number of markers in sample `j` with the specified observed event call. -/
def burden [Fintype M] (x : S → M → Option Event) (k : Event) (j : S) : ℕ :=
  (Finset.univ.filter fun m => x j m = some k).card

/-- The signed, normalized sum for one event kind; subtraction is in `ℝ`, not `ℕ`. -/
noncomputable def burdenChange [Fintype S] [Fintype M] (x y : S → M → Option Event)
    (k : Event) : ℝ :=
  ∑ j, ((burden y k j : ℝ) - burden x k j) / ((burden x k j : ℝ) + 1)

/-- The two positive temperature factors for amplification and deletion, respectively. -/
abbrev Temperatures := Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ)

/-- The proposed table's mismatch against the **original** measurements, as printed in §7. -/
noncomputable def mismatch [Fintype S] [Fintype M] (t : Temperatures)
    (x y : S → M → Option Event) : ℝ :=
  t.1.val * burdenChange x y .amplification + t.2.val * burdenChange x y .deletion

/-- With unchanged burden profiles the signed mismatch is zero. The converse need not hold. -/
theorem mismatch_of_burden_eq [Fintype S] [Fintype M] (t : Temperatures)
    {x y : S → M → Option Event} (h : ∀ k j, burden y k j = burden x k j) : mismatch t x y = 0 := by
  simp [mismatch, burdenChange, h]

/-- The source gives a probability only where its raw weight is between zero and one. -/
noncomputable def acceptance? (e : ℝ) : Option (Set.Icc (0 : ℝ) 1) :=
  if h : 1 - e ∈ Set.Icc (0 : ℝ) 1 then some ⟨1 - e, h⟩ else none

/-- A pair of distinct sample labels eligible for a within-stratum proposal. -/
abbrev SamplePair {S L : Type*} (stratum : S → L) :=
  {p : S × S // p.1 ≠ p.2 ∧ stratum p.1 = stratum p.2}

/-- Uniform mass on the *indices*, so repeated measured profiles retain their multiplicities. -/
noncomputable def uniformDraw (α : Type*) [Finite α] [Nonempty α] : PMF α := by
  letI : MeasurableSpace α := ⊤
  exact (ProbabilityTheory.uniformOn (Set.univ : Set α)).toPMF

/-- Draw each chromosome's assignment independently and uniformly within strata: uniform
mass on the Cartesian product of their finite permutation sets. -/
noncomputable def initialLaw [Finite C] [Fintype S] (stratum : S → L) :
    PMF (Assignment C stratum) := by
  letI : Nonempty (Assignment C stratum) := ⟨fun _ => ⟨Equiv.refl _, fun _ => rfl⟩⟩
  exact uniformDraw _

/-- Outcome given the proposed chromosome and pair. A successful coin keeps the proposed
assignment; failure keeps the current one. `none` means the formula was not a probability. -/
noncomputable def swapStep [DecidableEq C] [DecidableEq S] [Fintype S] [Fintype M]
    {stratum : S → L} (chr : M → C) (x : S → M → Option Event) (t : Temperatures)
    (σ : Assignment C stratum) (c : C) (pair : SamplePair stratum) :
    PMF (Option (Assignment C stratum)) :=
  let τ := swapOn σ c pair.val.1 pair.val.2 pair.property.2
  match acceptance? (mismatch t x (reassign chr x τ)) with
  | none => PMF.pure none
  | some p => (ProbabilityTheory.bernoulliMeasure true false p).toPMF.map
      (fun b => some (if b then τ else σ))

/-- Count the samples with both specified calls at the two specified markers. -/
def cooccurrences [Fintype S] (x : S → M → Option Event) (m n : M) (k q : Event) : ℕ :=
  (Finset.univ.filter fun j => x j m = some k ∧ x j n = some q).card

/-- A fixed number of swap steps from the initial uniform assignment, with the supplied
positive temperatures in chronological order. Initial labels respect both `lineage` and
`sublineage`; §7 specifies subsequent exchanges within `lineage`. Each proposal chooses a
uniform chromosome and an independent uniform ordered pair of distinct samples in one lineage.
Pooling eligible pairs is one explicit choice of lineage weights. With no eligible proposal,
or with an undefined acceptance weight, the outcome is `none`; later steps retain it. -/
noncomputable def assignmentLaw {U : Type*} [Finite C] [DecidableEq C] [Fintype S]
    [DecidableEq S] [Fintype M] (lineage : S → L) (sublineage : S → U) (chr : M → C)
    (x : S → M → Option Event) (temps : List Temperatures) :
    PMF (Option (Assignment C lineage)) := by
  classical
  let start := (initialLaw (C := C) fun j => (lineage j, sublineage j)).map fun σ =>
    some (fun c => ⟨(σ c).val, fun j => congrArg Prod.fst ((σ c).property j)⟩ :
      Assignment C lineage)
  exact temps.foldl (init := start) fun law t =>
    law.bind fun state => match state with
      | none => PMF.pure none
      | some σ =>
        if h : Nonempty (C × SamplePair lineage) then
          (uniformDraw (C × SamplePair lineage)).bind fun p => swapStep chr x t σ p.1 p.2
        else PMF.pure none

/-- **Disruption-preserving permutation null for co-occurrence of copy-number events**
(Zack et al., Online Methods §7). The distribution of the joint count for markers on distinct
chromosomes after a finite, nondecreasing temperature schedule. A defined draw gives the
count; `none` records exactly the mass of undefined runs, without renormalizing the others.
The burdens enter the acceptance calculation; they are not constrained to match exactly. -/
noncomputable def disruptionPreservingPermutationNull {U : Type*} [Finite C] [DecidableEq C]
    [Fintype S] [DecidableEq S] [Fintype M] (lineage : S → L) (sublineage : S → U) (chr : M → C)
    (x : S → M → Option Event) (temps : {ts : List Temperatures // ts.Pairwise (· ≤ ·)})
    (m n : M) (_hdiff : chr m ≠ chr n) (k q : Event) : PMF (Option ℕ) :=
  (assignmentLaw lineage sublineage chr x temps.val).map
    (Option.map fun σ => cooccurrences (reassign chr x σ) m n k q)

end Domains.Biology.CancerGenomics.CopyNumberPermutation

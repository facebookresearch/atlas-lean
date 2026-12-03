/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.CancerGenomics.CopyNumberPermutation
import Mathlib.Tactic.NormNum

/-! Boundary checks on small tables of measured calls. -/

public section

namespace DomainsTest.Biology.CancerGenomics.CopyNumberPermutation

open Domains.Biology.CancerGenomics.CopyNumberPermutation

private abbrev Table := Bool → Bool × Bool → Option Event
private def groupLabel (_ : Bool) := ()
private def observed : Assignment Bool groupLabel := fun _ => ⟨Equiv.refl _, fun _ => rfl⟩
private def pair : SamplePair groupLabel := ⟨(false, true), by decide⟩
private def exchanged := swapOn observed false false true (by rfl)
private def unitTemps : Temperatures := (⟨1, by norm_num⟩, ⟨1, by norm_num⟩)

-- Two amplifications in one sample, one on each chromosome.
private def coincident : Table := fun j m =>
  if !j && !m.2 then some .amplification else none

-- Two samples in one stratum give two possible labelings at each of two chromosomes.
-- The four joint assignments have equal mass, not just the two simultaneous shuffles.
example (σ : Assignment Bool groupLabel) : (initialLaw groupLabel σ).toReal = 1 / 4 := by
  have card : Fintype.card (Assignment Bool groupLabel) = 4 := by decide
  simp [initialLaw, uniformDraw, MeasureTheory.Measure.toPMF_apply,
    ProbabilityTheory.uniformOn_univ, card]

-- A one-chromosome exchange changes the joint count from one to zero.
example : cooccurrences coincident (false, false) (true, false) .amplification .amplification = 1 ∧
    cooccurrences (reassign Prod.fst coincident exchanged) (false, false) (true, false)
      .amplification .amplification = 0 := by decide

-- A label exchange across two distinct strata cannot be proposed.
example : IsEmpty (SamplePair (id : Bool → Bool)) :=
  ⟨fun p => p.property.1 p.property.2⟩

private theorem coincident_energy :
    mismatch unitTemps coincident (reassign Prod.fst coincident exchanged) = 2 / 3 := by
  have before (k : Event) (j : Bool) : burden coincident k j =
      (if k = .amplification ∧ j = false then 2 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst coincident exchanged) k j =
      (if k = .amplification then 1 else 0) := by cases k <;> cases j <;> decide
  norm_num [mismatch, unitTemps, burdenChange, Fintype.sum_bool, before, after]

-- For this proposal the acceptance probability is strictly between zero and one.
example : (acceptance? (mismatch unitTemps coincident (reassign Prod.fst coincident exchanged))).map
    Subtype.val = some (1 / 3) := by
  rw [coincident_energy]
  norm_num [acceptance?]

-- Check the coin's direction and the map onto assignments, not just the scalar formula.
example : (swapStep Prod.fst coincident unitTemps observed false pair (some exchanged)).toReal =
    1 / 3 := by
  classical
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  have h : acceptance? (mismatch unitTemps coincident (reassign Prod.fst coincident exchanged)) =
      some p := by rw [coincident_energy]; norm_num [acceptance?, p]
  have hd : exchanged ≠ observed := fun eq => by
    have := congrArg (fun (σ : Assignment Bool groupLabel) => (σ false).val false) eq
    exact Bool.noConfusion (show true = false from this)
  simp only [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 =
    exchanged from rfl, h, PMF.map_apply, tsum_fintype, Fintype.sum_bool]
  simp [hd, MeasureTheory.Measure.toPMF_apply, p, unitInterval.toNNReal]
  rfl

-- A deletion-only table exercises the other temperature and two markers in a single block.
private def deletionBlock : Table := fun j m =>
  if !j && !m.1 then some .deletion else none

private def deletionTemps (d : Set.Ioi (0 : ℝ)) : Temperatures := (⟨1, by norm_num⟩, d)

private theorem block_energy (d : Set.Ioi (0 : ℝ)) :
    mismatch (deletionTemps d) deletionBlock (reassign Prod.fst deletionBlock exchanged) =
      d.val * (4 / 3) := by
  have before (k : Event) (j : Bool) : burden deletionBlock k j =
      (if k = .deletion ∧ j = false then 2 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst deletionBlock exchanged) k j =
      (if k = .deletion ∧ j = true then 2 else 0) := by cases k <;> cases j <;> decide
  norm_num [mismatch, deletionTemps, burdenChange, Fintype.sum_bool, before, after]

-- At E = 1 the proposal has probability zero: the *current* state survives, not `none`.
example : swapStep Prod.fst deletionBlock (deletionTemps ⟨3 / 4, by norm_num⟩)
    observed false pair = PMF.pure (some observed) := by
  have h : acceptance? (mismatch (deletionTemps ⟨3 / 4, by norm_num⟩) deletionBlock
      (reassign Prod.fst deletionBlock exchanged)) = some 0 := by
    rw [block_energy]
    norm_num [acceptance?]
  simp only [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 =
    exchanged from rfl, h, ProbabilityTheory.bernoulliMeasure_zero, PMF.toPMF_dirac, PMF.pure_map]
  rfl

-- With a larger temperature the very same allowed proposal has weight -1/3, not zero.
example : swapStep Prod.fst deletionBlock (deletionTemps ⟨1, by norm_num⟩) observed false pair =
    PMF.pure none := by
  unfold swapStep
  have h : acceptance? (mismatch (deletionTemps ⟨1, by norm_num⟩) deletionBlock
      (reassign Prod.fst deletionBlock exchanged)) = none := by
    rw [block_energy]
    norm_num [acceptance?]
  simp only [show swapOn observed false pair.val.1 pair.val.2 pair.property.2 = exchanged
    from rfl, h]

-- Reassigning the first chromosome changes counts (1,2) to (0,3). Even a weight above one
-- is attainable: positive temperature and conservation of marginal frequencies do not bound it.
private def splitCalls : Table := fun j m =>
  if (!j && !m.1 && !m.2) || (j && m.1) then some .amplification else none

example : mismatch unitTemps splitCalls (reassign Prod.fst splitCalls exchanged) = -(1 / 6) ∧
    acceptance? (mismatch unitTemps splitCalls (reassign Prod.fst splitCalls exchanged)) =
      none := by
  have before (k : Event) (j : Bool) : burden splitCalls k j =
      (if k = .amplification then if j then 2 else 1 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst splitCalls exchanged) k j =
      (if k = .amplification ∧ j = true then 3 else 0) := by cases k <;> cases j <;> decide
  norm_num [mismatch, unitTemps, burdenChange, Fintype.sum_bool, before, after, acceptance?]

-- Signed terms can cancel: (1,1) becomes (0,2), yet E = 0 and the proposal is accepted.
private def separate : Table := fun j m =>
  if j == m.1 && !m.2 then some .amplification else none

example : swapStep Prod.fst separate unitTemps observed false pair = PMF.pure (some exchanged) := by
  have before (k : Event) (j : Bool) : burden separate k j =
      (if k = .amplification then 1 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst separate exchanged) k j =
      (if k = .amplification ∧ j = true then 2 else 0) := by cases k <;> cases j <;> decide
  have h : acceptance? (mismatch unitTemps separate (reassign Prod.fst separate exchanged)) =
      some 1 := by
    norm_num [mismatch, unitTemps, burdenChange, Fintype.sum_bool, before, after, acceptance?]
  simp only [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 =
    exchanged from rfl, h, ProbabilityTheory.bernoulliMeasure_one, PMF.toPMF_dirac, PMF.pure_map]
  rfl

-- With no swaps and singleton strata, the observed count is recovered with probability one.
/-- The null also covers a one-sample cohort without proposing a nonexistent distinct pair. -/
theorem singleton_initial_null :
    disruptionPreservingPermutationNull (fun _ : Unit => ()) (fun _ => ()) id
      (fun _ (m : Bool) => some (if m then .deletion else .amplification))
      ⟨[], by simp⟩ false true (by decide) .amplification .deletion = PMF.pure (some 1) := by
  unfold disruptionPreservingPermutationNull assignmentLaw
  simp only [List.foldl_nil, PMF.map_comp]
  apply Eq.trans _ (PMF.map_const (initialLaw (C := Bool) (fun _ : Unit => ((), ()))) (some 1))
  congr 1

-- Different sub-lineages can rule out an initial exchange even in the same lineage.
example (σ : Assignment Bool (fun j : Bool => ((), j))) (c : Bool) :
    (σ c).val false = false := congrArg Prod.snd ((σ c).property false)

-- The same cohort admits no pair; requesting one step must not fabricate a swap.
example : disruptionPreservingPermutationNull (fun _ : Unit => ()) (fun _ => ()) id
    (fun _ (_ : Bool) => some .amplification) ⟨[unitTemps], by simp⟩ false true (by decide)
    .amplification .amplification = PMF.pure none := by
  have empty : ¬ Nonempty (Bool × SamplePair (fun _ : Unit => ())) :=
    fun ⟨p⟩ => p.2.property.1 (Subsingleton.elim _ _)
  simp [disruptionPreservingPermutationNull, assignmentLaw, empty, Function.comp_def, PMF.pure_map]

end DomainsTest.Biology.CancerGenomics.CopyNumberPermutation

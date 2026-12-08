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

-- The projection agrees with the paper on the entire interval where 1 − E is a probability.
example (e : ℝ) (h : 1 - e ∈ Set.Icc (0 : ℝ) 1) : (acceptanceProbability e).val = 1 - e := by
  rw [acceptanceProbability, Set.projIcc_of_mem zero_le_one h]

-- Check the coin's direction and the map onto assignments, not just the scalar formula.
example : (swapStep Prod.fst coincident unitTemps observed false pair exchanged).toReal =
    1 / 3 := by
  classical
  let p : Set.Icc (0 : ℝ) 1 := ⟨1 / 3, by norm_num⟩
  have h : acceptanceProbability (mismatch unitTemps coincident (reassign Prod.fst coincident
      exchanged)) = p := by
    apply Subtype.ext
    rw [coincident_energy]
    norm_num [acceptanceProbability, Set.coe_projIcc, p]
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

-- Test the transition law with a zero threshold and with a strictly negative threshold (-1/3).
-- In both cases all mass stays on the current assignment, not a missing outcome.
private theorem reject_block (d : Set.Ioi (0 : ℝ)) (h : 1 ≤ d.val * (4 / 3)) :
    swapStep Prod.fst deletionBlock (deletionTemps d) observed false pair = PMF.pure observed := by
  have hz : acceptanceProbability (mismatch (deletionTemps d) deletionBlock
      (reassign Prod.fst deletionBlock exchanged)) = 0 := by
    rw [block_energy, acceptanceProbability, Set.projIcc_of_le_left zero_le_one (sub_nonpos.mpr h)]
    rfl
  simp [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 = exchanged
    from rfl, hz, PMF.pure_map]

example : swapStep Prod.fst deletionBlock (deletionTemps ⟨3 / 4, by norm_num⟩)
    observed false pair = PMF.pure observed := reject_block _ (by norm_num)

example : swapStep Prod.fst deletionBlock (deletionTemps ⟨1, by norm_num⟩)
    observed false pair = PMF.pure observed := reject_block _ (by norm_num)

-- Reassigning the first chromosome changes (1,2) to (0,3). The raw weight is 7/6;
-- the transition puts all mass on the proposal, not on the old assignment.
private def splitCalls : Table := fun j m =>
  if (!j && !m.1 && !m.2) || (j && m.1) then some .amplification else none

example : swapStep Prod.fst splitCalls unitTemps observed false pair = PMF.pure exchanged := by
  have before (k : Event) (j : Bool) : burden splitCalls k j =
      (if k = .amplification then if j then 2 else 1 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst splitCalls exchanged) k j =
      (if k = .amplification ∧ j = true then 3 else 0) := by cases k <;> cases j <;> decide
  have he : mismatch unitTemps splitCalls (reassign Prod.fst splitCalls exchanged) = -(1 / 6) := by
    norm_num [mismatch, unitTemps, burdenChange, Fintype.sum_bool, before, after]
  have h : acceptanceProbability (mismatch unitTemps splitCalls (reassign Prod.fst splitCalls
      exchanged)) = 1 := by
    apply Subtype.ext
    rw [he]
    norm_num [acceptanceProbability, Set.coe_projIcc]
  simp [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 = exchanged
    from rfl, h, PMF.pure_map]

-- Signed terms can cancel: (1,1) becomes (0,2), yet E = 0 and the proposal is accepted.
private def separate : Table := fun j m =>
  if j == m.1 && !m.2 then some .amplification else none

example : swapStep Prod.fst separate unitTemps observed false pair = PMF.pure exchanged := by
  have before (k : Event) (j : Bool) : burden separate k j =
      (if k = .amplification then 1 else 0) := by cases k <;> cases j <;> decide
  have after (k : Event) (j : Bool) : burden (reassign Prod.fst separate exchanged) k j =
      (if k = .amplification ∧ j = true then 2 else 0) := by cases k <;> cases j <;> decide
  have h : acceptanceProbability (mismatch unitTemps separate (reassign Prod.fst separate
      exchanged)) = 1 := by
    apply Subtype.ext
    norm_num [mismatch, unitTemps, burdenChange, Fintype.sum_bool, before, after,
      acceptanceProbability, Set.coe_projIcc]
  simp [swapStep, show swapOn observed false pair.val.1 pair.val.2 pair.property.2 = exchanged
    from rfl, h, PMF.pure_map]

/-- With no swap steps, the one-sample, two-marker table carrying both calls has count one. -/
theorem singleton_initial_null :
    disruptionPreservingPermutationNull (fun _ : Unit => ()) (fun _ => ()) id
      (fun _ (m : Bool) => some (if m then .deletion else .amplification))
      ⟨[], by simp⟩ ⟨(false, true), by decide⟩ .amplification .deletion = PMF.pure 1 := by
  unfold disruptionPreservingPermutationNull assignmentLaw
  simp only [List.foldl_nil, PMF.map_comp]
  apply Eq.trans _ (PMF.map_const (initialLaw (C := Bool) (fun _ : Unit => ((), ()))) 1)
  congr 1

-- Different sub-lineages can rule out an initial exchange even in the same lineage.
example (σ : Assignment Bool (fun j : Bool => ((), j))) (c : Bool) :
    (σ c).val false = false := congrArg Prod.snd ((σ c).property false)

-- Two requested swaps, but no eligible pair: the output is still the observed, nonzero count.
example : disruptionPreservingPermutationNull (fun _ : Unit => ()) (fun _ => ()) id
    (fun _ (m : Bool) => some (if m then .deletion else .amplification))
    ⟨[unitTemps, unitTemps], by simp⟩ ⟨(false, true), by decide⟩ .amplification .deletion =
      PMF.pure 1 := by
  have empty : ¬ Nonempty (Bool × SamplePair (fun _ : Unit => ())) :=
    fun ⟨p⟩ => p.2.property.1 (Subsingleton.elim _ _)
  simpa [disruptionPreservingPermutationNull, assignmentLaw, empty] using singleton_initial_null

end DomainsTest.Biology.CancerGenomics.CopyNumberPermutation

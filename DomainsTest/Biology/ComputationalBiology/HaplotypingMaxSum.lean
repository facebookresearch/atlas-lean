/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypingMaxSum

/-!
# An error-free read crossing a gap

The read `1 - 0` forces origin one when the first allele is fixed to zero. Its origin must
cross the unobserved middle site, where the observation itself contributes nothing.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace DomainsTest.Biology.ComputationalBiology.HaplotypingMaxSum

open Finset Cslib.Bioinformatics.Haplotyping Domains.Biology.ComputationalBiology.HaplotypingMaxSum

private def gapped : ReadData 1 3 where
  allele _ := ![some true, none, some false]
  err _ _ := 0
  err_nonneg _ _ := le_rfl
  err_lt_one _ _ := zero_lt_one
  covers _ := ⟨0, by decide⟩

example : 1 ∉ gapped.covered 0 ∧ 0 ∈ gapped.spanning 1 ∧ separator gapped 2 = {0} := by decide

example : (Factor.obs 0 (2 : Fin 3)).scope ⊆ gapped.cluster 2 :=
  observation_scope_at_site gapped (by decide)

private theorem first (σ : Finset (Fin 1)) : anchoredMessage gapped 1 σ =
    if 0 ∈ σ then 0 else ⊥ := by
  have h₀ : gapped.spanning 0 = {0} := by decide
  have h₁ : gapped.spanning 1 = {0} := by decide
  rw [anchoredMessage]
  simp [h₀, h₁, ReadData.siteScore, anchoredMessage]
  by_cases hσ : 0 ∈ σ <;> simp [ReadData.logObs, ReadData.obsProb, alleleProb, gapped, hσ]

example : anchoredMessage gapped 1 ∅ = ⊥ ∧ anchoredMessage gapped 1 {0} = 0 := by
  simp [first]

-- The intermediate gap does not allow the wrong origin to be chosen afresh.
example : anchoredMessage gapped 2 ∅ = ⊥ := by
  have h₁ : gapped.spanning 1 = {0} := by decide
  have h₂ : gapped.spanning 2 = {0} := by decide
  rw [anchoredMessage]
  simp [h₁, h₂, first]

private theorem score_cases (h : Fin 3 → Bool) (r : Fin 1 → Bool) :
    gapped.logLikelihood h r = if xor (h 0) (r 0) && !(xor (h 2) (r 0)) then 0 else ⊥ := by
  have hc : gapped.covered 0 = {0, 2} := by decide
  simp [ReadData.logLikelihood, ReadData.likelihood, hc]
  cases h 0 <;> cases h 2 <;> cases r 0 <;>
    simp [ReadData.obsProb, alleleProb, gapped]

example : gapped.logLikelihood ![false, false, true] ![true] = 0 ∧
    gapped.logLikelihood ![false, false, true] ![false] = ⊥ := by
  simp [score_cases]

-- An impossible first separator entry does not make the whole instance impossible.
example : anchoredMessage gapped 3 ∅ = 0 := by
  rw [anchoredMessage_root]
  apply le_antisymm
  · refine Finset.sup_le fun p _ => ?_
    rw [score_cases]
    split <;> simp
  · let p : (Fin 3 → Bool) × (Fin 1 → Bool) := (![false, false, true], ![true])
    have hv : gapped.logLikelihood p.1 p.2 = 0 := by simp [p, score_cases]
    rw [← hv]
    exact Finset.le_sup (f := fun x : (Fin 3 → Bool) × (Fin 1 → Bool) =>
      gapped.logLikelihood x.1 x.2) (mem_univ p)

-- The reads 00 and 01 cannot both be explained without an error. At q = 1/4 precisely
-- one flip is optimal, giving (3/4)^3 (1/4), rather than the unattainable (3/4)^4.
private noncomputable def conflicting : ReadData 2 2 where
  allele := ![![some false, some false], ![some false, some true]]
  err _ _ := 1 / 4
  err_nonneg _ _ := by norm_num
  err_lt_one _ _ := by norm_num
  covers := by decide

example : anchoredMessage conflicting 2 ∅ = (Real.log (27 / 256) : EReal) := by
  let z : Fin 2 → Bool := fun _ => false
  have hM : conflicting.IsMEC z z := by
    change conflicting.IsMEC (fun _ => false) (fun _ => false)
    unfold ReadData.IsMEC
    decide
  have hQ (i j : Fin 2) : conflicting.err i j = 1 / 4 := rfl
  have hc (i : Fin 2) : conflicting.covered i = univ := by revert i; decide
  have hval : conflicting.likelihood z z = 27 / 256 := by
    simp only [ReadData.likelihood, hc, Fin.prod_univ_two]
    norm_num [ReadData.obsProb, alleleProb, conflicting, z]
  rw [← (eq_root_iff_isMEC conflicting (by norm_num) (by norm_num) hQ z z).mpr hM,
    ReadData.logLikelihood, hval, ENNReal.log_ofReal_of_pos (by norm_num)]

end DomainsTest.Biology.ComputationalBiology.HaplotypingMaxSum

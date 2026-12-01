/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.TrinucleotideRates

/-!
# Tests for the context-dependent trinucleotide substitution model

The state space has `64` trinucleotides. With every substitution probability equal to `1` the
diagonal of the rate matrix is `-63`, and the transition matrices at `t ≥ 0` are row-stochastic
(non-vacuity witness of the rate-matrix hypothesis); with no substitutions the generator is `0`
and nothing changes. A negative off-diagonal probability breaks the rate-matrix property, so the
hypothesis `p a b ≥ 0` cannot be dropped. Concrete indel values: an insertion and a deletion in a
window of `10` positions, a value above `1` (so the `[0, 1]` condition is not automatic), the
value `0` when there are no ancestral bases, and the truncated `k + n - 1` at `k = n = 0`.
-/

@[expose] public section

open Finset Matrix ProbabilityTheory

namespace DomainsTest.Biology.Phylogenetics.TrinucleotideRates

open Domains.Biology.Phylogenetics.TrinucleotideRates

-- The model has `64` trinucleotide states.
example : Fintype.card (Fin 3 → Fin 4) = 64 := by
  simp

-- Two trinucleotides that differ at the middle position: `AAA` and `ACA`.
example : (![0, 0, 0] : Fin 3 → Fin 4) ≠ ![0, 1, 0] := by
  decide

-- Every substitution probability `1`, and every one `-1`.
def oneRates : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ := Matrix.of fun _ _ => 1

def negRates : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ := Matrix.of fun _ _ => -1

-- With every substitution probability `1`, each diagonal entry is `-63`.
example (Na : ℕ) (ins del : ℕ → ℕ) (a : Fin 3 → Fin 4) :
    (closeOutgroupModel oneRates Na ins del).rate a a = -63 := by
  rw [closeOutgroupModel_rate_apply_self,
    sum_congr rfl fun b hb => closeOutgroupModel_rate_apply_of_ne _ Na ins del
      (ne_of_mem_erase hb).symm]
  simp [oneRates, card_erase_of_mem]

-- With every substitution probability `1`, an off-diagonal entry is `1`.
example (Na : ℕ) (ins del : ℕ → ℕ) :
    (closeOutgroupModel oneRates Na ins del).rate ![0, 0, 0] ![0, 1, 0] = 1 := by
  rw [closeOutgroupModel_rate_apply_of_ne _ Na ins del (by decide)]
  rfl

-- Non-vacuity: nonnegative substitution probabilities give a rate matrix, and row-stochastic
-- transition matrices for `t ≥ 0`.
example (Na : ℕ) (ins del : ℕ → ℕ) :
    IsRateMatrix (closeOutgroupModel oneRates Na ins del).rate :=
  isRateMatrix_closeOutgroupModel_rate Na ins del fun _ _ _ => zero_le_one

example (Na : ℕ) (ins del : ℕ → ℕ) :
    (closeOutgroupModel oneRates Na ins del).transition 2 ∈
      rowStochastic ℝ (Fin 3 → Fin 4) :=
  closeOutgroupModel_transition_mem_rowStochastic Na ins del (fun _ _ _ => zero_le_one)
    (by norm_num)

-- A negative off-diagonal probability does not give a rate matrix.
example (Na : ℕ) (ins del : ℕ → ℕ) :
    ¬ IsRateMatrix (closeOutgroupModel negRates Na ins del).rate := by
  intro h
  have := h.nonneg_of_ne (i := ![0, 0, 0]) (j := ![0, 1, 0]) (by decide)
  rw [closeOutgroupModel_rate_apply_of_ne _ Na ins del (by decide)] at this
  norm_num [negRates] at this

-- With no substitutions the generator is `0` and every transition matrix is the identity.
example (Na : ℕ) (ins del : ℕ → ℕ) (t : ℝ) :
    (closeOutgroupModel 0 Na ins del).transition t = 1 := by
  have h : (closeOutgroupModel 0 Na ins del).rate = 0 := by
    ext a b
    simp [closeOutgroupModel_rate, MathlibExt.Biology.Phylogenetics.SubstitutionModels.gtrRate]
  rw [closeOutgroupModel_transition, h, ctmcTransition, smul_zero, NormedSpace.exp_zero]

-- The off-diagonal entries of `P t` start at slope `p a b`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (Na : ℕ) (ins del : ℕ → ℕ) :
    HasDerivAt (fun t => (closeOutgroupModel p Na ins del).transition t ![0, 0, 0] ![0, 1, 0])
      (p ![0, 0, 0] ![0, 1, 0]) 0 :=
  hasDerivAt_closeOutgroupModel_transition_apply_zero p Na ins del (by decide)

/-! ### The gap model -/

-- `1000` ancestral bases, `5` insertions of size `1` and `3` deletions of size `2`.
def insEx : ℕ → ℕ := fun k => if k = 1 then 5 else 0

def delEx : ℕ → ℕ := fun k => if k = 2 then 3 else 0

-- An insertion of size `1` in a window of `10` positions over a branch of length `2`:
-- `2 * (5 * 10 / 1000) = 1 / 10`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).insertion 2 1 10 = 1 / 10 := by
  norm_num [closeOutgroupModel_insertion, insEx]

-- A deletion of size `2` overlapping a window of `10` positions over a branch of length `2`:
-- `2 * ((2 + 10 - 1) * 3 / 1000) = 33 / 500`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).deletion 2 2 10 = 33 / 500 := by
  norm_num [closeOutgroupModel_deletion, delEx]

-- Over a branch of length `300` the first-order insertion value is `15`, not a probability.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).insertion 300 1 10 = 15 ∧
      ¬ (closeOutgroupModel p 1000 insEx delEx).insertion 300 1 10 ≤ 1 := by
  rw [closeOutgroupModel_insertion_le_one_iff p insEx delEx (by norm_num)]
  norm_num [closeOutgroupModel_insertion, insEx]

-- The criterion `t * ((k + n - 1) * del k) ≤ Na` for the deletion above: `66 ≤ 1000`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).deletion 2 2 10 ≤ 1 := by
  rw [closeOutgroupModel_deletion_le_one_iff p insEx delEx (by norm_num)]
  norm_num [delEx]

-- Linearity in time.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).insertion 2 1 10 =
      2 * (closeOutgroupModel p 1000 insEx delEx).insertion 1 1 10 :=
  closeOutgroupModel_insertion_eq_mul p 1000 insEx delEx 2 1 10

-- No ancestral bases: both values are `0`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) :
    (closeOutgroupModel p 0 insEx delEx).insertion 2 1 10 = 0 ∧
      (closeOutgroupModel p 0 insEx delEx).deletion 2 2 10 = 0 :=
  ⟨closeOutgroupModel_zero_insertion p insEx delEx 2 1 10,
    closeOutgroupModel_zero_deletion p insEx delEx 2 2 10⟩

-- At `k = n = 0` the truncated `k + n - 1` is `0`, so the deletion value is `0` whatever `del 0`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (t : ℝ) :
    (closeOutgroupModel p 1000 insEx (fun _ => 7)).deletion t 0 0 = 0 := by
  simp [closeOutgroupModel_deletion]

-- For `1 ≤ k + n` it is the real `k + n - 1`.
example (p : Matrix (Fin 3 → Fin 4) (Fin 3 → Fin 4) ℝ) (t : ℝ) :
    (closeOutgroupModel p 1000 insEx delEx).deletion t 2 10 = t * ((2 + 10 - 1) * 3 / 1000) := by
  rw [closeOutgroupModel_deletion_of_one_le p 1000 insEx delEx (by norm_num)]
  norm_num [delEx]

end DomainsTest.Biology.Phylogenetics.TrinucleotideRates

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.ComputationalBiology.TensorHaplotypeAssembly
import Mathlib.Tactic.NormNum

/-!
# Tests for minimum error correction as structured low-rank factorization
-/

open Domains.Biology.ComputationalBiology.TensorHaplotypeAssembly Matrix

/-- Two reads over two sites: read `0` shows allele `0` at site `0` only, and read `1` shows
allele `0` at site `1` only. -/
def twoReads : Fin 2 → Fin 2 → Option (Fin 4) := fun i j => if i = j then some 0 else none

/-- Three reads over one site, showing the alleles `0`, `1` and `2`. -/
def threeReads : Fin 3 → Fin 1 → Option (Fin 4) := fun i _ => some (Fin.castLE (by omega) i)

/-- Two covered fibres that differ count once, and an uncovered fibre never counts. -/
example : mismatch (some 0) (some 1) = 1 ∧ mismatch (some 2) (some 2) = 0 ∧
    mismatch none (some 3) = 0 := by
  decide

/-- One haplotype carrying allele `0` at both sites explains both reads: its MEC score is `0`,
and so is the least MEC score. -/
example : mecScore twoReads (fun (_ : Fin 2) (_ : Fin 1) => 0) = 0 := by
  decide

/-- With one haplotype, the three reads of `threeReads` disagree with every allele at least
twice: the MEC score of allele `0` is `2`. -/
example : mecScore threeReads (fun _ _ : Fin 1 => 0) = 2 := by
  decide

/-- The identity on `twoReads` (non-vacuity): assigning both reads to the only haplotype gives
`f(U, V̄) = 0`, the MEC score. -/
example : objective twoReads (of fun _ _ => 1)
    (haplotypeMatrix fun (_ : Fin 2) (_ : Fin 1) => 0) = 0 := by
  simp only [objective, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one,
    Fin.sum_univ_four, mask, readMatrix, haplotypeMatrix, Matrix.mul_apply, transpose_apply,
    Matrix.sub_apply, of_apply, twoReads]
  norm_num

/-- Why `Ω` is a set of (read, site) pairs: every site of `twoReads` is covered by some read, so
a projection keeping the entries of the covered sites keeps every entry, and the unmasked
`½ ‖R̄ - U V̄ᵀ‖_F²` is `1` while the MEC score is `0`. -/
example : (1 / 2 : ℝ) * ∑ i, ∑ e, (readMatrix twoReads -
    (of fun _ _ => 1 : Matrix (Fin 2) (Fin 1) ℝ) *
      (haplotypeMatrix fun (_ : Fin 2) (_ : Fin 1) => 0)ᵀ) i e ^ 2 = 1 := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_one, Fin.sum_univ_four,
    readMatrix, haplotypeMatrix, Matrix.mul_apply, transpose_apply, Matrix.sub_apply, of_apply,
    twoReads]
  norm_num

/-- With one haplotype, every MEC score of `threeReads` is at least `2`: each allele disagrees
with at least two of the three reads. -/
example : ∀ V : Fin 1 → Fin 1 → Fin 4, 2 ≤ mecScore threeReads V := by
  decide

/-- Why `V̄` ranges over unfoldings of haplotype tensors, whose fibres are basis vectors: on
`threeReads`, the zero matrix gives `f(U, 0) = 3 / 2`, below the bound `2` on every MEC score of
the previous example. -/
example : objective threeReads (of fun _ _ => 1) (0 : Matrix (Fin 1 × Fin 4) (Fin 1) ℝ) =
    3 / 2 := by
  simp only [objective, Fintype.sum_prod_type, Fin.sum_univ_three, Fin.sum_univ_one,
    Fin.sum_univ_four, transpose_zero, Matrix.mul_zero, sub_zero, mask, readMatrix, of_apply,
    threeReads]
  norm_num [Fin.ext_iff]

/-- Statements 1 and 2 on `threeReads`: the least MEC score is `2`, and it is the least value of
`f(U, V̄)` over assignments `U` and unfoldings of haplotype tensors. -/
example : ∃ x : ℝ, x = 2 ∧
    IsLeast (Set.range fun V : Fin 1 → Fin 1 → Fin 4 => (mecScore threeReads V : ℝ)) x ∧
    IsLeast {y | ∃ (U : Matrix (Fin 3) (Fin 1) ℝ) (V : Fin 1 → Fin 1 → Fin 4),
      (∀ i, ∃ p, U i = Pi.single p 1) ∧ objective threeReads U (haplotypeMatrix V) = y} x := by
  obtain ⟨x, hx, hy⟩ := (mecScore_lowRankFactorization (k := 1) threeReads).2.1
  refine ⟨x, le_antisymm ?_ ?_, hx, hy⟩
  · have h := hx.2 ⟨fun _ _ => 0, rfl⟩
    have h2 : mecScore threeReads (fun _ _ : Fin 1 => 0) = 2 := by decide
    simp only [h2] at h
    exact_mod_cast h
  · obtain ⟨V, hV⟩ := hx.1
    have h2 : ∀ V : Fin 1 → Fin 1 → Fin 4, 2 ≤ mecScore threeReads V := by decide
    rw [← hV]
    show (2 : ℝ) ≤ (mecScore threeReads V : ℝ)
    exact_mod_cast h2 V

/-- Statement 4 on one round of the alternation (non-vacuity), with one read showing allele `0`
at one site, two haplotypes and `C = 1`: `U` assigns the read to haplotype `1`, and `V̄` has the
entry `1 / 2` for haplotype `0` in row `(0, 0)` and `0` elsewhere. Then `U'`, which assigns the
read to haplotype `0`, minimizes `f(·, V̄)` over the matrices `X` whose rows are standard basis
vectors, since `f(X, V̄)` is `1 / 8` when `X` assigns the read to haplotype `0` and `1 / 2` when
it assigns it to haplotype `1`, and the projected gradient step at `U'` gives
`f(U', V̄') ≤ f(U, V̄)`. -/
example : let R : Fin 1 → Fin 1 → Option (Fin 4) := fun _ _ => some 0
    let U : Matrix (Fin 1) (Fin 2) ℝ := of fun _ => Pi.single 1 1
    let W : Matrix (Fin 1 × Fin 4) (Fin 2) ℝ :=
      of fun e p => if e = (0, 0) ∧ p = 0 then 1 / 2 else 0
    let U' : Matrix (Fin 1) (Fin 2) ℝ := of fun _ => Pi.single 0 1
    let G := -((mask R (readMatrix R - U' * Wᵀ))ᵀ * U')
    let α := 1 * (∑ e, ∑ p, G e p ^ 2) / ∑ i, ∑ e, mask R (U' * Gᵀ) i e ^ 2
    objective R U' (of fun e p => max 0 (min 1 ((W - α • G) e p))) ≤ objective R U W := by
  intro R U W U'
  have hf : ∀ X : Matrix (Fin 1) (Fin 2) ℝ, ∀ p, X 0 = Pi.single p 1 →
      objective R X W = (1 / 2) * (1 - if p = 0 then 1 / 2 else 0) ^ 2 := by
    intro X p hp
    simp only [objective, Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two,
      Fin.sum_univ_four, mask, readMatrix, Matrix.mul_apply, transpose_apply, Matrix.sub_apply,
      of_apply, hp, R, W]
    fin_cases p <;> norm_num [Pi.single_apply]
  have hU' : objective R U' W = 1 / 8 := by
    rw [hf U' 0 rfl]
    norm_num
  refine (mecScore_lowRankFactorization R).2.2.2.2 U (fun _ => ⟨1, rfl⟩) W U'
    (fun _ => ⟨0, rfl⟩) (isMinOn_iff.2 fun X hX => ?_) 1 ⟨one_pos, one_lt_two⟩
  obtain ⟨p, hp⟩ := hX 0
  rw [hU', hf X p hp]
  split_ifs <;> norm_num

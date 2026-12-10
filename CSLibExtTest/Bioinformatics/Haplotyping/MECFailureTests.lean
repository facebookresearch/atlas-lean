/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Bioinformatics.Haplotyping.MECFailure
import Mathlib.Tactic.NormNum

/-! # MEC comparisons and error-law boundary tests -/

namespace Cslib.Bioinformatics.Haplotyping.MECFailureTests

open ReadData Finset
open scoped unitInterval

private def full {n m : ℕ} [NeZero m] (a : Fin n → Fin m → Bool) : ReadData n m where
  allele i j := some (a i j)
  err _ _ := 0
  err_nonneg _ _ := le_rfl
  err_lt_one _ _ := zero_lt_one
  covers _ := ⟨0, by simp⟩

private def ref (_ : Fin 2) : Bool := false

-- Two entirely inverted reads from the first copy and a correct read from the other:
-- a strict error majority at both sites but the true haplotype is globally optimal.
private def inverted : ReadData 3 2 := full fun _ _ => true
private def origins (i : Fin 3) : Bool := decide (i = 2)

example : (inverted.observedReads 0).card < 2 * inverted.siteErrors ref origins 0 ∧
    inverted.profiledMEC ref = 0 ∧
    inverted.profiledMEC (Function.update ref 0 (!ref 0)) = 3 := by decide

example : inverted.IsMEC ref (fun _ => true) := by
  intro g t
  exact Nat.zero_le _

-- Both rows tie between copies and both columns tie between votes. A different haplotype
-- nevertheless fits perfectly: absence of strict majorities does not imply recovery.
private def crossed : ReadData 2 2 := full fun i j => decide (i = j)

example : (∀ j, 2 * crossed.siteErrors ref (fun _ => false) j = (crossed.observedReads j).card) ∧
    crossed.profiledMEC ref = 2 ∧
    crossed.profiledMEC (Function.update ref 0 (!ref 0)) = 0 := by decide

-- Equality in the column threshold need not give a strict descent, even with close rows.
private def tied : ReadData 2 2 := full fun i j => decide (i = 1 ∧ j = 0)

example : (∀ i, 2 * tied.rowFlips ref i false ≤ (tied.covered i).card) ∧
    2 * tied.siteErrors ref (fun _ => false) 0 = (tied.observedReads 0).card ∧
    tied.profiledMEC (Function.update ref 0 (!ref 0)) = tied.profiledMEC ref := by decide

-- Rows 10, 10, 01. The flipped candidate improves even with the origins frozen; choosing
-- its own minimizing origins makes its score strictly better still.
private def splitReads : ReadData 3 2 := full fun i j => decide ((i = 2) ↔ (j = 1))

example : splitReads.profiledMEC ref = 3 ∧
    splitReads.flips (Function.update ref 0 (!ref 0)) (fun _ => false) = 2 ∧
    splitReads.profiledMEC (Function.update ref 0 (!ref 0)) = 0 := by decide

example (t : Fin 3 → Bool) : ¬ splitReads.IsMEC ref t ∧ ¬ splitReads.IsMEC (fun _ => true) t :=
  splitReads.not_isMEC_of_site_majority ref (fun _ => false) 0 (by decide) (by decide) t

-- Observed depths 2, 2, 1, 0. Read 1 spans, but does not observe, site 1.
private def sparse : ReadData 3 4 where
  allele i j := if (i = 0 ∧ j ≤ 1) ∨ (i = 1 ∧ (j = 0 ∨ j = 2)) ∨ (i = 2 ∧ j = 1)
    then some false else none
  err _ _ := 0
  err_nonneg _ _ := le_rfl
  err_lt_one _ _ := zero_lt_one
  covers := by decide

example : 1 ∈ sparse.spanning 1 ∧ 1 ∉ sparse.observedReads 1 ∧ sparse.observedReads 3 = ∅ :=
  by decide

-- At the endpoint where every observed cell flips, a hole stays missing and the likelihood
-- metadata stays zero. Counting the generated calls gives the full observed depth, not a span.
example : let e : sparse.ErrorPattern := fun _ => Set.univ
    let X := sparse.withErrors (fun _ => false) (fun _ => false) e
    X.allele 1 1 = none ∧ X.allele 1 2 = some true ∧ X.err 1 2 = 0 ∧
      X.siteErrors (fun _ => false) (fun _ => false) 0 = 2 := by
  dsimp only
  have hgap : 1 ∉ sparse.observedReads 1 := by decide
  have hcall : 1 ∈ sparse.observedReads 2 := by decide
  rw [siteErrors_withErrors]
  simp [withErrors, hgap, hcall, Set.ncard_univ]
  exact ⟨rfl, by decide⟩

private def safe (D : ReadData 3 4) := {e : D.ErrorPattern | ∀ j,
  2 * (D.withErrors (fun _ => false) (fun _ => false) e).siteErrors
    (fun _ => false) (fun _ => false) j ≤ (D.observedReads j).card}

private theorem sparse_law (p : I) : (sparse.errorLaw p).real (safe sparse) =
    ((1 - (p : ℝ)) ^ 2 + 2 * (p : ℝ) * (1 - p)) ^ 2 * (1 - p) := by
  rw [safe, prob_no_site_majority]
  have c0 : (sparse.observedReads 0).card = 2 := by decide
  have c1 : (sparse.observedReads 1).card = 2 := by decide
  have c2 : (sparse.observedReads 2).card = 1 := by decide
  have c3 : (sparse.observedReads 3).card = 0 := by decide
  norm_num [Fin.prod_univ_four, c0, c1, c2, c3, sum_range_succ, sq]

example : (sparse.errorLaw ⟨1 / 4, by constructor <;> norm_num⟩).real (safe sparse) =
    675 / 1024 := by
  rw [sparse_law]
  norm_num

example : (sparse.errorLaw 0).real (safe sparse) = 1 := by simp [sparse_law]
example : (sparse.errorLaw 1).real (safe sparse) = 0 := by simp [sparse_law]

private def empty : ReadData 0 0 where
  allele i := i.elim0
  err i := i.elim0
  err_nonneg i := i.elim0
  err_lt_one i := i.elim0
  covers i := i.elim0

example : empty.profiledMEC Fin.elim0 = 0 := by decide

example (p : I) : (empty.errorLaw p).real {e | ∀ j, 2 *
    (empty.withErrors Fin.elim0 Fin.elim0 e).siteErrors Fin.elim0 Fin.elim0 j ≤
    (empty.observedReads j).card} = 1 := by
  rw [prob_no_site_majority]
  simp

end Cslib.Bioinformatics.Haplotyping.MECFailureTests

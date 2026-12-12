/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.TheoryOfComputation.ThreeXorToExactThreeCNF
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.NormNum

/-!
# Tests for the XOR-to-exact-3-CNF gadget

Use two opposite-parity equations on the same three distinct variables.
Test the clause structure and both satisfaction branches, the decoded
MAX-3SAT objective, and the optimum of seven satisfied clauses out of eight.
-/

namespace CSLibExtTest.TheoryOfComputation.ThreeXorToExactThreeCNF

open MetaMathlibExt.Complexity.KeyTheorems.ThreeXorToExactThreeCNF
open MetaMathlibExt.BitstringEncoding

private def evenConstraint : XorConstraint := ⟨0, 1, 2, false⟩

private def oddConstraint : XorConstraint := ⟨0, 1, 2, true⟩

private def system : List XorConstraint := [evenConstraint, oddConstraint]

private theorem system_nonempty : system ≠ [] := by
  simp [system]

private theorem system_distinct :
    ∀ c ∈ system, c.x1 ≠ c.x2 ∧ c.x1 ≠ c.x3 ∧ c.x2 ≠ c.x3 := by
  simp [system, evenConstraint, oddConstraint]

private theorem system_bounded : ∀ c ∈ system, c.x1 < 3 ∧ c.x2 < 3 ∧ c.x3 < 3 := by
  simp [system, evenConstraint, oddConstraint]

example : (xorSysCNF system).length = 8 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  simpa [system] using properties.1

example (b : Bool) (C : Cslib.Logic.LegacyPL.CNFClause)
    (hC : C ∈ xorGadget ⟨0, 1, 2, b⟩) :
    C.length = 3 ∧ ∀ l ∈ C, l.1 = 0 ∨ l.1 = 1 ∨ l.1 = 2 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  apply properties.2.1 ⟨0, 1, 2, b⟩ _ C hC
  cases b <;> simp [system, evenConstraint, oddConstraint]

example (b : Bool) (v : ℕ → Bool) :
    xorConstraintSat v ⟨0, 1, 2, b⟩ ↔
      ∀ C ∈ xorGadget ⟨0, 1, 2, b⟩, Cslib.Logic.LegacyPL.CNFClause.Satisfies v C := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  apply properties.2.2.1 ⟨0, 1, 2, b⟩ _ v
  cases b <;> simp [system, evenConstraint, oddConstraint]

example (b : Bool) :
    ((xorGadget ⟨0, 1, 2, b⟩).filter
      (fun C => C.any (fun l => (if l.1 = 2 then b else false) == l.2))).length = 4 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have hc : (⟨0, 1, 2, b⟩ : XorConstraint) ∈ system := by
    cases b <;> simp [system, evenConstraint, oddConstraint]
  exact (properties.2.2.2.1 _ hc (fun i => if i = 2 then b else false)).1
    (by simp [xorConstraintSat])

example (b : Bool) :
    ((xorGadget ⟨0, 1, 2, b⟩).filter
      (fun C => C.any (fun l => (if l.1 = 2 then !b else false) == l.2))).length = 3 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have hc : (⟨0, 1, 2, b⟩ : XorConstraint) ∈ system := by
    cases b <;> simp [system, evenConstraint, oddConstraint]
  exact (properties.2.2.2.1 _ hc (fun i => if i = 2 then !b else false)).2
    (by simp [xorConstraintSat])

private theorem xor_count_one (a : List Bool) : xorSysSatCount system a = 1 := by
  simp only [system, evenConstraint, oddConstraint, xorSysSatCount,
    List.filter_cons, List.filter_nil]
  cases h0 : a.getD 0 false <;> cases h1 : a.getD 1 false <;>
    cases h2 : a.getD 2 false <;> simp_all

example (b0 b1 b2 : Bool) :
    (satisfiedCount (xorSysCNF system) [b0, b1, b2] : ℚ) = 7 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have h := properties.2.2.2.2.1 [b0, b1, b2] rfl
  rw [xor_count_one] at h
  norm_num [system] at h
  exact h

example : MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal
    (bitEncode ([false, false, false], xorSysCNF system)) [] = 7 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  rw [properties.2.2.2.2.2.1 _ _ _ (bitDecode_bitEncode _) rfl (by simp)]
  decide

example (b0 b1 b2 : Bool) :
    MetaMathlibExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal
      (bitEncode ([false, false, false], xorSysCNF system)) [b0, b1, b2] = 7 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have hlen : [b0, b1, b2].length ≤
      (bitEncode ([false, false, false], xorSysCNF system)).length := by
    change 3 ≤ (delimit (bitEncode [false, false, false]) ++
      bitEncode (xorSysCNF system)).length
    rw [List.length_append, length_delimit]
    have he : (bitEncode [false, false, false]).length = 9 := rfl
    rw [he]
    omega
  rw [properties.2.2.2.2.2.1 _ _ _ (bitDecode_bitEncode _) rfl hlen]
  have h := properties.2.2.2.2.1 [b0, b1, b2] rfl
  rw [xor_count_one] at h
  norm_num [system] at h
  exact h

private theorem xor_opt_one : xorSysOpt system 3 = 1 := by
  classical
  unfold xorSysOpt
  apply (Finset.max'_eq_iff _ _ 1).mpr
  constructor
  · exact Finset.mem_image.mpr ⟨fun _ => false, Finset.mem_univ _, by simp [xor_count_one]⟩
  · intro q hq
    obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hq
    simp [xor_count_one]

example : cnfOptVal (xorSysCNF system) 3 = 7 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have h := properties.2.2.2.2.2.2.1
  rw [xor_opt_one] at h
  norm_num [system] at h
  exact h

example : cnfOptVal (xorSysCNF system) 3 / 8 = 7 / 8 := by
  have properties := three_xor_to_exact_three_cnf_gadget system 3
    system_nonempty system_distinct system_bounded
  have h := properties.2.2.2.2.2.2.2
  rw [xor_opt_one] at h
  convert h using 1 <;> norm_num [system]

end CSLibExtTest.TheoryOfComputation.ThreeXorToExactThreeCNF

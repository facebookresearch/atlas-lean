/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Domains.Biology.Biophysics.LtiTransferIdentifiabilityTransferDegreeBounds

/-!
Tests for the LTI transfer degree bounds on two non-degenerate two-state structures: a
compartmental structure exercising all four bounds (both denominators and, via
compartmentality, both numerators), and a genuinely non-compartmental structure exercising
the two denominator bounds.
-/

namespace DomainsTest.Biology.LtiTransferIdentifiabilityTransferDegreeBounds

open WantedExt.Biology.LtiTransferIdentifiabilityWanted
open scoped Matrix

/-- Two-compartment test structure with a benign `2 × 2` state matrix. -/
noncomputable def testStruct : LTIStructure 2 1 1 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun _ => !![-1, 0; 1, -2]
  B := fun _ => !![1; 0]
  C := fun _ => !![1, 1]
  x0 := fun _ => ![1, 0]

/-- The test structure is compartmental. -/
theorem testStruct_compartmental : IsCompartmental testStruct := by
  intro θ _
  refine ⟨?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [testStruct]
  · intro j
    fin_cases j <;> simp [testStruct, Fin.sum_univ_two]

/-- Degree bounds on the test structure: both denominator bounds and, via
compartmentality, both numerator bounds. -/
example : ((transferV testStruct (fun _ => 0) 0).denom.natDegree ≤ 2)
    ∧ ((transferW testStruct (fun _ => 0) 0 0).denom.natDegree ≤ 2)
    ∧ ((transferV testStruct (fun _ => 0) 0).num.natDegree ≤ 2 - 1)
    ∧ ((transferW testStruct (fun _ => 0) 0 0).num.natDegree ≤ 2 - 1) := by
  have h := transfer_degree_bounds 2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    testStruct Set.univ_nonempty 1 (by norm_num) (fun hm => absurd hm (by norm_num))
  obtain ⟨hVden, hWden, hnum⟩ := h
  have hmem : (fun _ : Fin 1 => (0 : ℝ)) ∈ testStruct.Theta := Set.mem_univ _
  obtain ⟨hVnum, hWnum⟩ := hnum testStruct_compartmental (fun _ => 0) hmem
  exact ⟨hVden _ hmem _, hWden _ hmem _ _, hVnum _, hWnum _ _⟩

/-- Two-state test structure that is not compartmental (negative off-diagonal). -/
noncomputable def testStructNoncomp : LTIStructure 2 1 1 1 where
  Theta := Set.univ
  Theta_open := isOpen_univ
  A := fun _ => !![0, -5; 0, 0]
  B := fun _ => !![1; 0]
  C := fun _ => !![1, 1]
  x0 := fun _ => ![0, 1]

/-- The second test structure is genuinely not compartmental. -/
theorem testStructNoncomp_not : ¬ IsCompartmental testStructNoncomp := by
  intro hcon
  obtain ⟨hoff, -⟩ := hcon (fun _ => 0) (Set.mem_univ _)
  have h := hoff 0 1 (by decide)
  simp [testStructNoncomp] at h
  norm_num at h

/-- Denominator bounds hold without compartmentality. -/
example : ((transferV testStructNoncomp (fun _ => 0) 0).denom.natDegree ≤ 2)
    ∧ ((transferW testStructNoncomp (fun _ => 0) 0 0).denom.natDegree ≤ 2) := by
  have h := transfer_degree_bounds 2 1 1 1 (by norm_num) (by norm_num) (by norm_num)
    testStructNoncomp Set.univ_nonempty 1 (by norm_num) (fun hm => absurd hm (by norm_num))
  obtain ⟨hVden, hWden, -⟩ := h
  have hmem : (fun _ : Fin 1 => (0 : ℝ)) ∈ testStructNoncomp.Theta := Set.mem_univ _
  exact ⟨hVden _ hmem _, hWden _ hmem _ _⟩

end DomainsTest.Biology.LtiTransferIdentifiabilityTransferDegreeBounds

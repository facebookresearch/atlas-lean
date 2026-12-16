/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.ComputationalBiology.HaplotypeCompassGraphColorGadget
import Mathlib.Data.List.Range

/-! # The actual matrix of the coloring gadget

The matrix below is the matrix decoded from the existing canonical instance, with no
change to its interpretation. When all graph endpoints are in range, all constraints have
two distinct in-range SNPs, with equality precisely for pairs containing the reference SNP.
-/

@[expose] public section

namespace Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

open WantedExt.Biology.ComputationalBiology.HaplotypeCompassGraphWanted

-- The entry of a two-covered-site fragment at an in-range position.
theorem constraintRow_getD (width : ℕ) (e : PhaseConstraint) (k : Fin width) :
    (constraintRow width e).getD k 2 =
      if k.val = e.left then 0 else if k.val = e.right then (if e.same then 0 else 1) else 2 := by
  have hk : k.val < (constraintRow width e).length := by
    simp [constraintRow]
  rw [← List.getElem_eq_getD (h := hk) 2]
  simp [constraintRow]

/-- The matrix of the two-covered-site fragment rows, with the same fragment index type
as the encoded matrix. -/
def constraintMatrix (width : ℕ) (cs : List PhaseConstraint) :
    Fin (cs.map (constraintRow width)).length → Fin width → Option Bool :=
  fun r k =>
    let e := cs.get ⟨r.val, by simpa using r.isLt⟩
    if k.val = e.left then some false else
      if k.val = e.right then some (if e.same then false else true) else none

-- The direct matrix formula is exactly the existing decoded matrix, not a replacement quantity.
theorem matrixOf_instanceOfGraph (n : ℕ) (es : List (ℕ × ℕ)) :
    matrixOf (instanceOfGraph n es) = constraintMatrix (3 * n + 1) (constraints n es) := by
  unfold matrixOf instanceOfGraph constraintMatrix
  funext r k
  simp only [List.get_eq_getElem, List.getElem_map]
  rw [constraintRow_getD]
  split_ifs <;> rfl

-- Valid graph endpoints give distinct in-range constraint endpoints with a consistent pair phasing.
theorem constraints_valid (n : ℕ) (es : List (ℕ × ℕ))
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    ∀ e ∈ constraints n es, e.left < 3 * n + 1 ∧ e.right < 3 * n + 1 ∧
      e.left ≠ e.right ∧ e.same = decide (e.left = 0 ∨ e.right = 0) := by
  intro e he
  rcases List.mem_append.mp he with he | he
  · obtain ⟨v, hv, he⟩ := List.mem_flatMap.mp he
    have hvn := List.mem_range.mp hv
    simp only [vertexConstraints, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [site] <;> omega
  · obtain ⟨q, hq, he⟩ := List.mem_flatMap.mp he
    obtain ⟨hqes, hqne⟩ := List.mem_filter.mp hq
    have hqn : q.1 ≠ q.2 := by simpa using hqne
    obtain ⟨hu, hv⟩ := hes q hqes
    simp only [edgeConstraints, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [site] <;> omega

end Domains.Biology.ComputationalBiology.HaplotypeCompassGraph.ColorGadget

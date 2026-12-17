/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import Domains.Biology.Neuroscience.DoubleRedundancy

/-!
# Tests of the double-redundancy lattice and the fifteen-for-free property

The tests use the intersection-style single-target redundancy `testRed`, which takes the
real subsystem information between the intersection of the source family and the target.
The fifteen-for-free theorem applies with the nonzero bottom atom `1`, and its three
conclusions (the bottom value, a valid double-redundancy function with an atom
decomposition, and the sum to the time-delayed mutual information) plus uniqueness of the
atom collection are derived as corollaries.
-/

namespace DomainsTest.Biology.Neuroscience.DoubleRedundancy

open Finset MeasureTheory
open WantedExt.Biology.DoubleRedundancyWanted

/-- Intersection-style single-target redundancy: the subsystem information between the
intersection of the source family and the target, with the direction selected by `d`. -/
private noncomputable def testRed {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))) :
    Bool → SourceFamily → ComponentSet → ℝ
  | false, α, t => subsystemInformation p (α.inf id) t
  | true, α, t => subsystemInformation p t (α.inf id)

private theorem testRed_inf_insert {α : SourceFamily} {a b : ComponentSet}
    (ha : a ∈ α) (hsub : a ⊆ b) : (insert b α).inf id = α.inf id := by
  rw [Finset.inf_insert]
  have hle : α.inf id ≤ b := le_trans (Finset.inf_le ha) hsub
  exact inf_eq_right.mpr hle

private theorem isSingleTargetRedundancy_testRed {S T : Type*} [MeasurableSpace S]
    [MeasurableSpace T] (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T))) :
    IsSingleTargetRedundancy p (testRed p) := by
  constructor
  · intro a b _ _
    constructor
    · change subsystemInformation p (({a} : SourceFamily).inf id) b =
        subsystemInformation p a b
      rw [Finset.inf_singleton]; rfl
    · change subsystemInformation p a (({b} : SourceFamily).inf id) =
        subsystemInformation p a b
      rw [Finset.inf_singleton]; rfl
  · intro d α t a b _ _ ha hsub
    cases d
    · change subsystemInformation p ((insert b α).inf id) t =
        subsystemInformation p (α.inf id) t
      rw [testRed_inf_insert ha hsub]
    · change subsystemInformation p t ((insert b α).inf id) =
        subsystemInformation p t (α.inf id)
      rw [testRed_inf_insert ha hsub]

/-- The fifteen-for-free property on the intersection-style redundancy with bottom atom `1`. -/
example {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (hfiniteMI : InformationTheory.measureMutualInformation p ≠ ⊤) :
    ∃! atom : DoubleNode → ℝ,
      atom (∅, ∅) = 1 ∧
      (∃ cap : SourceFamily → SourceFamily → ℝ,
        IsDoubleRedundancy p (testRed p) cap ∧ IsAtomDecomposition cap atom) ∧
      (InformationTheory.measureMutualInformation p).toReal = ∑ n, atom n :=
  existsUnique_fifteenForFree p hfiniteMI (testRed p)
    (isSingleTargetRedundancy_testRed p) 1

/-- The bottom atom and the sum to the time-delayed mutual information. -/
example {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (hfiniteMI : InformationTheory.measureMutualInformation p ≠ ⊤) :
    ∃ atom : DoubleNode → ℝ, atom (∅, ∅) = 1 ∧
      (InformationTheory.measureMutualInformation p).toReal = ∑ n, atom n := by
  obtain ⟨atom, ⟨hb, _, hsum⟩, _⟩ := existsUnique_fifteenForFree p hfiniteMI
    (testRed p) (isSingleTargetRedundancy_testRed p) 1
  exact ⟨atom, hb, hsum⟩

/-- Any two valid atom collections with bottom atom `1` agree. -/
example {S T : Type*} [MeasurableSpace S] [MeasurableSpace T]
    (p : ProbabilityMeasure ((Fin 2 → S) × (Fin 2 → T)))
    (hfiniteMI : InformationTheory.measureMutualInformation p ≠ ⊤)
    (atom1 atom2 : DoubleNode → ℝ)
    (h1 : atom1 (∅, ∅) = 1 ∧
      (∃ cap : SourceFamily → SourceFamily → ℝ,
        IsDoubleRedundancy p (testRed p) cap ∧ IsAtomDecomposition cap atom1) ∧
      (InformationTheory.measureMutualInformation p).toReal = ∑ n, atom1 n)
    (h2 : atom2 (∅, ∅) = 1 ∧
      (∃ cap : SourceFamily → SourceFamily → ℝ,
        IsDoubleRedundancy p (testRed p) cap ∧ IsAtomDecomposition cap atom2) ∧
      (InformationTheory.measureMutualInformation p).toReal = ∑ n, atom2 n) :
    atom1 = atom2 := by
  obtain ⟨atom, _, huniq⟩ := existsUnique_fifteenForFree p hfiniteMI
    (testRed p) (isSingleTargetRedundancy_testRed p) 1
  exact (huniq atom1 h1).trans (huniq atom2 h2).symm

end DomainsTest.Biology.Neuroscience.DoubleRedundancy

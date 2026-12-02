/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.SetTheory.Cardinal.LargeCardinal.NormalFineUltrafilter

open Cardinal Filter Set MetaMathlibExt

namespace MathlibExtTest

-- The prerequisite module has no public membership lemma. This local bridge is used only
-- to construct concrete points of its subtype and identify their cardinalities in the tests.
private theorem small_iff {κ lam : Cardinal.{0}} {s : Set (Set.Iio lam.ord)} :
    s ∈ powersetCardLT κ lam ↔ #s < Cardinal.lift.{1} κ := by
  unfold powersetCardLT
  rfl

private theorem pure_complete {X : Type*} (x : X) (κ : Cardinal) :
    CardinalInterFilter (pure x : Filter X) κ := by
  constructor
  intro S _ hS
  simp only [Filter.mem_pure, mem_sInter] at hS ⊢
  exact hS

private def emptyPoint (κ : Cardinal.{0}) (hκ : 0 < κ) : powersetCardLT κ κ :=
  ⟨∅, small_iff.mpr (by simpa using hκ)⟩

-- At κ = λ = 1 the only small subset is empty. Every cone therefore contains the
-- empty point. The pressing-down condition is vacuous because nothing is in that point.
private theorem normalOne :
    IsNormalFineUltrafilter (pure (emptyPoint 1 (by simp))) := by
  let p := emptyPoint 1 (by simp)
  have hf : IsFineUltrafilter (pure p) := by
    refine IsFineUltrafilter.mk le_rfl (pure_complete p _) (fun x ↦ ?_)
    have hx : #x.val = 0 := Cardinal.lt_one_iff.mp (by simpa using small_iff.mp x.property)
    have he : x.val = ∅ := Cardinal.mk_set_eq_zero_iff.mp hx
    exact Ultrafilter.mem_pure.mpr (by simp [p, emptyPoint, he])
  refine IsNormalFineUltrafilter.mk hf (fun X hX f hreg ↦ ?_)
  exact (show f ⟨p, Ultrafilter.mem_pure.mp hX⟩ ∈ (∅ : Set _) from
    hreg ⟨p, Ultrafilter.mem_pure.mp hX⟩).elim

-- Client: the principal ultrafilter at the empty point for κ = λ = 1 contains diagonal
-- intersections of all sequences of its members.
example (X : Set.Iio (1 : Cardinal.{0}).ord → Set (powersetCardLT 1 1))
    (hX : ∀ i, X i ∈ (pure (emptyPoint 1 (by simp)) : Ultrafilter _)) :
    {x | ∀ i ∈ x.val, x ∈ X i} ∈ (pure (emptyPoint 1 (by simp)) : Ultrafilter _) :=
  (isNormalFineUltrafilter_iff_diagonal.mp normalOne).2 X hX

-- Conversely, verify the diagonal condition independently at the empty point and use it
-- to certify normality, with fineness already established.
example : IsNormalFineUltrafilter (pure (emptyPoint 1 (by simp))) := by
  apply isNormalFineUltrafilter_iff_diagonal.mpr
  refine ⟨normalOne.fine, fun X _ ↦ Ultrafilter.mem_pure.mpr ?_⟩
  intro i hi
  exact hi.elim

-- At κ = λ = 2, the empty point still gives a complete ultrafilter, but it is not fine:
-- a singleton is a small subset and its cone does not contain the empty point.
example : ¬ IsFineUltrafilter (pure (emptyPoint 2 (by simp))) := by
  let p := emptyPoint 2 (by simp)
  let i : Set.Iio (2 : Cardinal.{0}).ord := ⟨0, by simp⟩
  let x : powersetCardLT 2 2 := ⟨{i}, small_iff.mpr (by rw [mk_singleton]; simp)⟩
  intro h
  have hsub : ({i} : Set _) ⊆ ∅ := Ultrafilter.mem_pure.mp (h.cone_mem x)
  exact (hsub (mem_singleton i)).elim

end MathlibExtTest

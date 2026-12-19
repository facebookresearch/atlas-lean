/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExtTest.AlgebraicTopology.SimplicialSet.SubdivisionHornJoint
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs

/-! # Read back the chart legs and a strict flag of the horn support pushout -/

public section

set_option autoImplicit false

open CategoryTheory Opposite Finset
open scoped Simplicial

namespace MathlibExtTest.SubdividedHornSupportTests

open MathlibExtTest.SubdivisionHornJoint

abbrev finalVertex : Vertex 2 := ULift.up (2 : Fin 3)

/-- Mark a support by whether it contains vertex two. -/
def mark : Support →o Fin 2 where
  toFun s := if finalVertex ∈ s.val then 1 else 0
  monotone' := by
    intro s t h
    by_cases hs : finalVertex ∈ s.val
    · have ht := (show s.val ⊆ t.val from h) hs
      simp [hs, ht]
    · simp [hs]

abbrev markHom : PartOrd.of Support ⟶ PartOrd.of (Fin 2) := PartOrd.ofHom mark

abbrev readout : nerve Support ⟶ nerve (Fin 2) := PartOrd.nerveFunctor.map markHom

private theorem agree :
    leftJoint ≫ (modelLeft ≫ readout) = rightJoint ≫ (modelRight ≫ readout) := by
  have he := congrArg (fun f : chartNerve 0 ⟶ nerve Support => f ≫ readout) support_pushout.w
  simpa only [Category.assoc] using he

/-- The chosen descender of the actual support pushout for the support marking. -/
noncomputable def descended : nerve Support ⟶ nerve (Fin 2) :=
  support_pushout.desc (modelLeft ≫ readout) (modelRight ≫ readout) agree

/-- The descender has both specified restrictions on the named charts. -/
theorem readout_legs :
    modelLeft ≫ descended = modelLeft ≫ readout ∧
    modelRight ≫ descended = modelRight ≫ readout :=
  ⟨support_pushout.inl_desc _ _ agree, support_pushout.inr_desc _ _ agree⟩

private def leftAt (i : Fin 2) : Support :=
  if i = 0 then ⟨{⟨0⟩}, by decide, Or.inl (by decide)⟩
  else ⟨leftSupport, by decide, Or.inl (by decide)⟩

private def rightAt (i : Fin 2) : Support :=
  if i = 0 then ⟨{⟨1⟩}, by decide, Or.inr (by decide)⟩
  else ⟨rightSupport, by decide, Or.inr (by decide)⟩

private theorem leftAt_monotone : Monotone leftAt := by
  change ∀ i j : Fin 2, i ≤ j → (leftAt i).val ⊆ (leftAt j).val
  decide

private theorem rightAt_monotone : Monotone rightAt := by
  change ∀ i j : Fin 2, i ≤ j → (rightAt i).val ⊆ (rightAt j).val
  decide

/-- The whole flag `{0} ⊂ {0,1}`. -/
noncomputable def leftFlag : (nerve Support).obj (op ⦋1⦌) := leftAt_monotone.functor

/-- The whole flag `{1} ⊂ {1,2}`. -/
noncomputable def rightFlag : (nerve Support).obj (op ⦋1⦌) := rightAt_monotone.functor

private theorem left_preimage :
    ∃ x : (chartNerve 1).obj (op ⦋1⦌), modelLeft.app (op ⦋1⦌) x = leftFlag := by
  rcases degreewise_cover (op ⦋1⦌) leftFlag with hl | hr
  · exact hl.2
  · have h := hr.1
    change leftSupport ⊆ rightSupport at h
    exact ((by decide : ¬ leftSupport ⊆ rightSupport) h).elim

private theorem right_preimage :
    ∃ x : (chartNerve 1).obj (op ⦋1⦌), modelRight.app (op ⦋1⦌) x = rightFlag := by
  rcases degreewise_cover (op ⦋1⦌) rightFlag with hl | hr
  · have h := hl.1
    change rightSupport ⊆ leftSupport at h
    exact ((by decide : ¬ rightSupport ⊆ leftSupport) h).elim
  · exact hr.2

private theorem right_joint_constant (z : (chartNerve 0).obj (op ⦋1⦌)) :
    (modelRight.app (op ⦋1⦌) (rightJoint.app (op ⦋1⦌) z)).obj (0 : Fin 2) =
      (modelRight.app (op ⦋1⦌) (rightJoint.app (op ⦋1⦌) z)).obj (1 : Fin 2) := by
  have h₀ := joint_legs.2.1 (z.obj (0 : Fin 2))
  have h₁ := joint_legs.2.1 (z.obj (1 : Fin 2))
  have h : (rightJoint.app (op ⦋1⦌) z).obj (0 : Fin 2) =
      (rightJoint.app (op ⦋1⦌) z).obj (1 : Fin 2) :=
    PartialOrder.NonemptyFiniteChains.ext (h₀.trans h₁.symm)
  exact congrArg (fun s : Chain 1 => rightFaces s) h

/-- The left chart's concrete edge is sent to the constant flag at zero. -/
theorem left_readout :
    (∃ x : (chartNerve 1).obj (op ⦋1⦌), modelLeft.app (op ⦋1⦌) x = leftFlag) ∧
    (descended.app (op ⦋1⦌) leftFlag).obj (0 : Fin 2) = (0 : Fin 2) ∧
    (descended.app (op ⦋1⦌) leftFlag).obj (1 : Fin 2) = (0 : Fin 2) := by
  obtain ⟨x, hx⟩ := left_preimage
  have he : descended.app (op ⦋1⦌) leftFlag = readout.app (op ⦋1⦌) leftFlag := by
    rw [← hx]
    exact congrArg (fun f : chartNerve 1 ⟶ nerve (Fin 2) => f.app (op ⦋1⦌) x) readout_legs.1
  rw [he]
  refine ⟨⟨x, hx⟩, ?_, ?_⟩
  · change mark (leftAt 0) = 0
    decide
  · change mark (leftAt 1) = 0
    decide

/-- The right flag is absent from the left chart, and its descended marking is the strict
edge from zero to one. -/
theorem right_readout :
    (rightFlag.obj (0 : Fin 2)).val = {⟨1⟩} ∧
    (rightFlag.obj (1 : Fin 2)).val = {⟨1⟩, ⟨2⟩} ∧
    (∃ x : (chartNerve 1).obj (op ⦋1⦌), modelRight.app (op ⦋1⦌) x = rightFlag) ∧
    (¬ ∃ x : (chartNerve 1).obj (op ⦋1⦌), modelLeft.app (op ⦋1⦌) x = rightFlag) ∧
    (descended.app (op ⦋1⦌) rightFlag).obj (0 : Fin 2) = (0 : Fin 2) ∧
    (descended.app (op ⦋1⦌) rightFlag).obj (1 : Fin 2) = (1 : Fin 2) := by
  obtain ⟨x, hx⟩ := right_preimage
  have he : descended.app (op ⦋1⦌) rightFlag = readout.app (op ⦋1⦌) rightFlag := by
    rw [← hx]
    exact congrArg (fun f : chartNerve 1 ⟶ nerve (Fin 2) => f.app (op ⦋1⦌) x) readout_legs.2
  rw [he]
  refine ⟨rfl, rfl, ⟨x, hx⟩, ?_, ?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, ⟨_, hz⟩, _⟩ := (exact_overlap (op ⦋1⦌) y x).mp (hy.trans hx.symm)
    have h := right_joint_constant z
    rw [hz, hx] at h
    exact (by decide : rightAt 0 ≠ rightAt 1) h
  · change mark (rightAt 0) = 0
    decide
  · change mark (rightAt 1) = 1
    decide

end MathlibExtTest.SubdividedHornSupportTests

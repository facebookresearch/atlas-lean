/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.ModelTheory.LocalDataLogic

open FirstOrder LocalDataLogic

namespace LocalDataLogicTest

-- The directed equality compares the first field to the second, not its converse.
private def Γ : Set (Fin 2 × Fin 2) := {((0 : Fin 2), (1 : Fin 2))}

private def model : DataStructure Unit 2 where
  Node := Bool
  finite_node := inferInstance
  nonempty_node := ⟨false⟩
  label _ := {true}
  data x i := if x then (if i = 0 then 3 else 7) else (if i = 0 then 7 else 2)

private theorem forward : model.Edge Γ (false, 0) (true, 1) := by
  right
  exact ⟨rfl, by decide⟩

example : ¬ model.Edge Γ (true, 1) (false, 0) := by
  rintro (⟨h, _⟩ | ⟨h, _⟩)
  · exact Bool.noConfusion h
  · change (1, 0) = (0, 1) at h
    exact (by decide : (1 : Fin 2) ≠ 0) (congrArg Prod.fst h)

private theorem reached : (true, 1) ∈ model.Ball Γ 1 false := by
  let _ := model.quiver Γ
  exact ⟨0, Quiver.Path.nil.cons (PLift.up forward), by decide⟩

example : (true, 0) ∈ model.Ball Γ 2 false := by
  let _ := model.quiver Γ
  have within : model.Edge Γ (true, 1) (true, 0) := Or.inl ⟨rfl, by decide⟩
  let p : Quiver.Path ((false, 0) : model.Node × Fin 2) (true, 1) :=
    Quiver.Path.nil.cons (PLift.up forward)
  refine ⟨0, p.cons (PLift.up within), ?_⟩
  change 2 ≤ 2
  exact Nat.le_refl 2

private theorem notReachedAtZero (j : Fin 2) : ¬ (true, j) ∈ model.Ball Γ 0 false := by
  let _ := model.quiver Γ
  rintro ⟨i, p, hp⟩
  have h := p.eq_of_length_zero (Nat.eq_zero_of_le_zero hp)
  exact Bool.noConfusion (congrArg Prod.fst h)

private theorem fieldNotReached : ¬ (true, 0) ∈ model.Ball Γ 1 false := by
  intro h
  rcases (model.mem_ball_one_iff Γ false (true, 0)).mp h with he | ⟨i, he⟩
  · exact Bool.noConfusion he
  · rcases he with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact Bool.noConfusion hs
    · change (i, 0) = (0, 1) at hs
      exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hs)

-- A node may survive the view without retaining all its data values.
private def reachedNode : model.View Γ 1 false := ⟨true, 1, reached⟩

example : model.viewData Γ 1 false model.freshValues reachedNode 1 = 7 := by
  unfold DataStructure.viewData
  rw [ite_eq_left (show (reachedNode.val, (1 : Fin 2)) ∈ model.Ball Γ 1 false from reached)]
  rfl

example : model.viewData Γ 1 false model.freshValues reachedNode 0 ≠ 3 := by
  unfold DataStructure.viewData
  have h : ¬ (reachedNode.val, (0 : Fin 2)) ∈ model.Ball Γ 1 false := fieldNotReached
  rw [ite_eq_right h]
  exact model.freshValues.avoids (true, 0) (true, 0)

-- The modality actually evaluates the unary predicate at the anchor, not at another node.
private def hasLabel : (language Unit Γ).Formula Unit :=
  Language.Relations.formula₁ (L := language Unit Γ) (DataRelation.unary ()) (.var ())

example : (LocalFormula.atView (Γ := Γ) 0 hasLabel : LocalFormula Unit Γ 1).Realize
    model 1 (fun _ ↦ true) := by
  change true = true
  rfl

example : ¬ (LocalFormula.atView (Γ := Γ) 0 hasLabel : LocalFormula Unit Γ 1).Realize
    model 1 (fun _ ↦ false) := by
  change ¬ false = true
  decide

-- An inner quantifier sees only the view: the same anchor and sentence change truth at radius one.
private def labeledBody : (language Unit Γ).BoundedFormula Unit 1 :=
  Language.Relations.boundedFormula₁ (L := language Unit Γ) (DataRelation.unary ())
    (.var (.inr 0))

private def someLabel : LocalFormula Unit Γ 1 := .atView 0 labeledBody.ex

private theorem someLabel_iff (r : ℕ) : someLabel.Realize model r (fun _ ↦ false) ↔
    ∃ b : model.View Γ r false, b.val = true := by
  let _ := model.viewStructure Γ r false model.freshValues
  change labeledBody.ex.Realize (fun _ : Unit ↦ model.anchor Γ r false) Fin.elim0 ↔ _
  rw [Language.BoundedFormula.realize_ex]
  rfl

example : someLabel.Realize model 1 (fun _ ↦ false) :=
  (someLabel_iff 1).mpr ⟨reachedNode, rfl⟩

example : ¬ someLabel.Realize model 0 (fun _ ↦ false) := by
  intro h
  obtain ⟨⟨b, i, hb⟩, he⟩ := (someLabel_iff 0).mp h
  change b = true at he
  subst b
  exact notReachedAtZero i hb

example : LocalFormula.IsExistential
    (.ex (.atView 0 hasLabel) : LocalFormula Unit Γ 0) :=
  .ex (.atView 0 hasLabel)

example : ¬ LocalFormula.IsExistential (.neg someLabel) := by
  intro h
  cases h

-- The first-order atom compares selected fields in order, independently of the edge API.
private def compares : (language Unit Γ).Formula (Fin 2) :=
  Language.Relations.formula₂ (L := language Unit Γ)
    (DataRelation.dataEq ⟨((0 : Fin 2), (1 : Fin 2)), rfl⟩) (.var 0) (.var 1)

example : (letI := model.toStructure Γ; compares.Realize (![false, true] : Fin 2 → model.Node)) :=
  rfl

example : ¬ (letI := model.toStructure Γ
    compares.Realize (![true, false] : Fin 2 → model.Node)) := by
  change (3 : ℕ) ≠ 2
  decide

-- These coordinates agree in the original data. Only the labeled node's second field
-- lies in the radius-one ball, so the first field must no longer match the anchor.
private def correlatedModel : DataStructure Unit 2 where
  Node := Bool
  finite_node := inferInstance
  nonempty_node := ⟨false⟩
  label _ := {true}
  data x i := if x then (if i = 0 then 2 else 7) else (if i = 0 then 7 else 2)

private def matchingLabelBody : (language Unit Γ).BoundedFormula Unit 1 :=
  labeledBody ⊓ Language.Relations.boundedFormula₂ (L := language Unit Γ)
    (DataRelation.dataEq ⟨((0 : Fin 2), (1 : Fin 2)), rfl⟩) (.var (.inr 0)) (.var (.inl ()))

private def matchingLabel : LocalFormula Unit Γ 1 := .atView 0 matchingLabelBody.ex

private theorem matchingLabel_iff (r : ℕ) :
    matchingLabel.Realize correlatedModel r (fun _ ↦ false) ↔
      ∃ b : correlatedModel.View Γ r false, b.val = true ∧
        correlatedModel.viewData Γ r false correlatedModel.freshValues b 0 =
          correlatedModel.viewData Γ r false correlatedModel.freshValues
            (correlatedModel.anchor Γ r false) 1 := by
  let _ := correlatedModel.viewStructure Γ r false correlatedModel.freshValues
  change matchingLabelBody.ex.Realize (fun _ : Unit ↦ correlatedModel.anchor Γ r false)
    Fin.elim0 ↔ _
  rw [Language.BoundedFormula.realize_ex]
  simp only [matchingLabelBody, Language.BoundedFormula.realize_inf]
  rfl

private theorem correlatedForward : correlatedModel.Edge Γ (false, 0) (true, 1) :=
  Or.inr ⟨rfl, by decide⟩

private theorem correlatedFirstNotReached : ¬ (true, 0) ∈ correlatedModel.Ball Γ 1 false := by
  intro h
  rcases (correlatedModel.mem_ball_one_iff Γ false (true, 0)).mp h with he | ⟨i, he⟩
  · exact Bool.noConfusion he
  · rcases he with ⟨hs, _⟩ | ⟨hs, _⟩
    · exact Bool.noConfusion hs
    · exact (by decide : (0 : Fin 2) ≠ 1) (congrArg Prod.snd hs)

example : ¬ matchingLabel.Realize correlatedModel 1 (fun _ ↦ false) := by
  intro h
  obtain ⟨b, hb, hv⟩ := (matchingLabel_iff 1).mp h
  have hmiss : ¬ (b.val, (0 : Fin 2)) ∈ correlatedModel.Ball Γ 1 false := by
    rw [hb]
    exact correlatedFirstNotReached
  have hkeep : ((correlatedModel.anchor Γ 1 false).val, (1 : Fin 2)) ∈
      correlatedModel.Ball Γ 1 false := correlatedModel.mem_ball_self Γ 1 false 1
  unfold DataStructure.viewData at hv
  rw [ite_eq_right hmiss, ite_eq_left hkeep] at hv
  exact correlatedModel.freshValues.avoids (b.val, 0) (false, 1) hv

-- One further arrow switches fields at the labeled node and restores the original match.
example : matchingLabel.Realize correlatedModel 2 (fun _ ↦ false) := by
  let _ := correlatedModel.quiver Γ
  have within : correlatedModel.Edge Γ (true, 1) (true, 0) := Or.inl ⟨rfl, by decide⟩
  let p : Quiver.Path ((false, 0) : correlatedModel.Node × Fin 2) (true, 1) :=
    Quiver.Path.nil.cons (PLift.up correlatedForward)
  have reached : (true, 0) ∈ correlatedModel.Ball Γ 2 false :=
    ⟨0, p.cons (PLift.up within), Nat.le_refl 2⟩
  let b : correlatedModel.View Γ 2 false := ⟨true, 0, reached⟩
  have hb : (b.val, (0 : Fin 2)) ∈ correlatedModel.Ball Γ 2 false := reached
  have ha : ((correlatedModel.anchor Γ 2 false).val, (1 : Fin 2)) ∈
      correlatedModel.Ball Γ 2 false := correlatedModel.mem_ball_self Γ 2 false 1
  refine (matchingLabel_iff 2).mpr ⟨b, rfl, ?_⟩
  unfold DataStructure.viewData
  rw [ite_eq_left hb, ite_eq_left ha]
  rfl

-- The outer equality and disjunction inspect their full variable assignment.
example : ¬ (LocalFormula.equal 0 1 : LocalFormula Unit Γ 2).Realize model 1 ![false, true] := by
  change false ≠ true
  decide

private def eitherLabeled : LocalFormula Unit Γ 2 := .or (.atView 0 hasLabel) (.atView 1 hasLabel)

example : eitherLabeled.Realize model 1 ![false, true] := Or.inr rfl

example : ¬ eitherLabeled.Realize model 1 ![false, false] := by
  change ¬ (false = true ∨ false = true)
  decide

-- The unlabeled node, not the labeled one, witnesses the external existential.
example : (LocalFormula.ex (.neg (.atView 0 hasLabel)) : LocalFormula Unit Γ 0).Realize
    model 1 Fin.elim0 := by
  refine ⟨false, ?_⟩
  change false ≠ true
  decide

example : LocalFormula.Satisfiable.{0, 0} (Γ := Γ) 1 (.ex (.atView 0 hasLabel)) :=
  ⟨model, true, rfl⟩

example : ¬ LocalFormula.Satisfiable (Label := Unit) (Γ := Γ) 1 (.ex (.atView 0 ⊥)) := by
  rintro ⟨_, _, h⟩
  exact h

example : DataSat.{0, 0} (Label := Unit) Γ ⊤ := ⟨model, not_false⟩

-- A universal falsum cannot hold on a nonempty carrier.
example : ¬ DataSat (Label := Unit) Γ (∀' ⊥) := by
  rintro ⟨A, h⟩
  obtain ⟨a⟩ := A.nonempty_node
  exact h a

example : LocalFormula.IsExistential
    ((LocalFormula.equal 0 0).and (.neg (.equal 0 1)) : LocalFormula Unit Γ 2) :=
  .and (.equal 0 0) (.ne 0 1)

end LocalDataLogicTest

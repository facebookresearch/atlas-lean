/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

import CSLibExt.Logics.FirstOrder.NilpotentMinimum
import Mathlib.Basic.Countable.Basic
import Mathlib.Data.Fin.Rev
import Mathlib.Order.Fin.Basic
import Mathlib.Order.Sum.Order
import Mathlib.Tactic.NormNum

/-! Regression tests for named NM-chains, cutoff, binding, and partial evaluation. -/

namespace Cslib.Logic.FOL.NilpotentMinimum

-- The two named chains containing the midpoint differ there from the midpoint-free chain.
example : midpoint ∈ nmInfinity.carrier := by
  refine Or.inl ⟨1, ?_⟩
  apply Subtype.ext
  norm_num [reciprocal, midpoint]

example : midpoint ∉ nmInfinityMinus.carrier := fun h ↦ h.2 rfl

example : midpoint ∈ nmInfinityPrime.carrier := Or.inr rfl

-- Negation, strong conjunction, and implication on the subchain restrict the standard operations.
example :
    let x : nmInfinity.carrier := ⟨reciprocal 2, Or.inl ⟨2, rfl⟩⟩
    ((nmInfinity.induced.neg x).val : ℝ) = 2 / 3 := by
  change (1 : ℝ) - 1 / ((2 : ℝ) + 1) = 2 / 3
  norm_num

example :
    let x : nmInfinity.carrier := ⟨reciprocal 2, Or.inl ⟨2, rfl⟩⟩
    let y : nmInfinity.carrier := nmInfinity.induced.neg x
    ((nmInfinity.induced.tensor x y).val : ℝ) = 0 ∧
      ((nmInfinity.induced.tensor y y).val : ℝ) = 2 / 3 ∧
      ((nmInfinity.induced.impl y x).val : ℝ) = 1 / 3 := by
  dsimp only
  simp only [Subchain.coe_induced_tensor, Subchain.coe_induced_impl, Subchain.coe_induced_neg]
  have hx : (reciprocal 2 : ℝ) = 1 / 3 := by
    change (1 : ℝ) / ((2 : ℝ) + 1) = 1 / 3
    norm_num
  have hy : (standardChain.neg (reciprocal 2) : ℝ) = 2 / 3 := by
    change (1 : ℝ) - (reciprocal 2 : ℝ) = 2 / 3
    rw [hx]
    norm_num
  have hny : (standardChain.neg (standardChain.neg (reciprocal 2)) : ℝ) = 1 / 3 := by
    rw [standardChain.neg_neg, hx]
  refine ⟨?_, ?_, ?_⟩
  · have hle : reciprocal 2 ≤ standardChain.neg (standardChain.neg (reciprocal 2)) := by
      rw [standardChain.neg_neg]
    simp [Chain.tensor, hle]
  · have hnot : ¬ standardChain.neg (reciprocal 2) ≤
        standardChain.neg (standardChain.neg (reciprocal 2)) := by
      change ¬ (standardChain.neg (reciprocal 2) : ℝ) ≤
        (standardChain.neg (standardChain.neg (reciprocal 2)) : ℝ)
      rw [hy, hny]
      norm_num
    simp [Chain.tensor, hnot, hy]
  · have hnot : ¬ standardChain.neg (reciprocal 2) ≤ reciprocal 2 := by
      change ¬ (standardChain.neg (reciprocal 2) : ℝ) ≤ (reciprocal 2 : ℝ)
      rw [hy, hx]
      norm_num
    simp [Chain.impl, hnot, hny, hx]

-- The first non-endpoint lower point gives 3/4 on reflection in the third chain.
example : ∃ x : nmInfinityPrime.carrier, (x.val : ℝ) = 3 / 4 := by
  have h : (standardChain.neg (lowerApproach 1) : ℝ) = 3 / 4 := by
    rw [coe_neg_lowerApproach]
    norm_num
  exact ⟨⟨standardChain.neg (lowerApproach 1), Or.inl (Or.inr ⟨1, rfl⟩)⟩, h⟩

private def three : Chain (Fin 3) where
  neg := Fin.rev
  antitone_neg := fun _ _ h ↦ Fin.rev_le_rev.mpr h
  neg_neg := Fin.rev_involutive

-- The midpoint is a fixed point, but its strong conjunction with itself is bottom.
example : three.neg (1 : Fin 3) = 1 := by decide
example : three.tensor (1 : Fin 3) 1 = 0 := by decide
example : three.tensor (1 : Fin 3) 2 = 1 := by decide
example : three.impl (2 : Fin 3) 1 = 1 := by decide
example : three.impl (1 : Fin 3) 1 = 2 := by decide

private def onePred : Signature where
  Constants := Unit
  Predicates n := Fin (if n = 1 then 1 else 0)
  countable := by infer_instance

private def point (t : Term onePred) : Formula onePred :=
  .atom (n := 1) (0 : Fin 1) (fun _ ↦ t)

private def values (b : Bool) : Fin 3 := if b then 2 else 1

private def unaryModel {A M : Type} (c : M) (f : M → A) : Model onePred A M where
  nonempty := ⟨c⟩
  constant _ := c
  predicate {n} p xs := by
    by_cases h : n = 1
    · subst n
      exact f (xs 0)
    · have impossible : Fin 0 := cast (by simp [onePred, h]) p
      exact Fin.elim0 impossible

private def model : Model onePred (Fin 3) Bool := unaryModel false values

private def env : ℕ → Bool := fun _ ↦ false

example : (point (.var 0)).IsMonadic := ⟨rfl, fun _ ↦ ⟨0, rfl⟩⟩

example : ¬ (point (.const ())).IsMonadic := by
  rintro ⟨_, h⟩
  obtain ⟨_, h⟩ := h 0
  cases h

example : model.Eval three (point (.const ())) env 1 := by
  change (1 : Fin 3) = values false
  rfl

private theorem point_at (s : ℕ → Bool) (b : Bool) :
    model.Eval three (point (.var 0)) (Function.update s 0 b) (values b) := by
  change values b = values (Function.update s 0 b 0)
  rw [Function.update_self]

private theorem glb_values : IsGLB (Set.range values) (1 : Fin 3) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    cases b <;> decide
  · exact fun _ h ↦ h ⟨false, rfl⟩

private theorem lub_values : IsLUB (Set.range values) (2 : Fin 3) := by
  refine ⟨?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    cases b <;> decide
  · exact fun _ h ↦ h ⟨true, rfl⟩

example : model.Eval three (.all 0 (point (.var 0))) env 1 :=
  ⟨values, point_at env, glb_values⟩

example : model.Eval three (.ex 0 (point (.var 0))) env 2 :=
  ⟨values, point_at env, lub_values⟩

example : ¬ model.Eval three (.all 0 (point (.var 0))) env 2 := by
  intro h
  have h₁ : model.Eval three (.all 0 (point (.var 0))) env 1 := ⟨values, point_at env, glb_values⟩
  have eq := model.eval_unique three _ env h₁ h
  exact (by decide : (1 : Fin 3) ≠ 2) eq

-- The inner binder shadows the outer binder, rather than leaving the variable frozen.
example : model.Eval three (.all 0 (.ex 0 (point (.var 0)))) env 2 := by
  refine ⟨fun _ ↦ 2, fun b ↦ ⟨values, point_at (Function.update env 0 b), lub_values⟩, ?_⟩
  refine ⟨?_, fun a h ↦ h ⟨false, rfl⟩⟩
  rintro _ ⟨b, rfl⟩
  exact le_rfl

private theorem bool_glb (f : Bool → Fin 3) : ∃ a, IsGLB (Set.range f) a := by
  refine ⟨min (f false) (f true), ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    cases b
    · exact min_le_left _ _
    · exact min_le_right _ _
  · exact fun _ h ↦ le_min (h ⟨false, rfl⟩) (h ⟨true, rfl⟩)

private theorem bool_lub (f : Bool → Fin 3) : ∃ a, IsLUB (Set.range f) a := by
  refine ⟨max (f false) (f true), ?_, ?_⟩
  · rintro _ ⟨b, rfl⟩
    cases b
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact fun _ h ↦ max_le (h ⟨false, rfl⟩) (h ⟨true, rfl⟩)

example : ¬ MonadicTautology.{0, 0, 0} three (.all 0 (point (.var 0))) := by
  intro h
  have hs : model.Safe three := model.safe_of_bounds three bool_glb bool_lub
  have ht := (model.value_top_iff three hs _).mp (h.2 model hs) env
  have h₁ : model.Eval three (.all 0 (point (.var 0))) env 1 := ⟨values, point_at env, glb_values⟩
  exact (by decide : (1 : Fin 3) ≠ ⊤) (model.eval_unique three _ env h₁ ht)

example : MonadicTautology.{0, 0, 0} three (Formula.top (L := onePred)) := by
  refine ⟨⟨trivial, trivial⟩, ?_⟩
  intro M model hs
  apply (model.value_top_iff three hs _).mpr
  exact fun _ ↦ ⟨⊥, ⊥, rfl, rfl, (three.impl_self ⊥).symm⟩

-- A non-complete NM-chain: increasing naturals followed by decreasing naturals.
-- The right summand has no least element, and the left summand has no greatest one.
private abbrev Gap := ℕ ⊕ₗ ℕᵒᵈ

private def low (n : ℕ) : Gap := toLex (.inl n)
private def high (n : ℕ) : Gap := toLex (.inr (OrderDual.toDual n))

private def gapNeg : Gap → Gap
  | .inl n => high n
  | .inr n => low (OrderDual.ofDual n)

private def gap : Chain Gap where
  neg := gapNeg
  antitone_neg := by
    rintro (a | a) (b | b) h
    · have hab : a ≤ b := Sum.Lex.inl_le_inl_iff.mp h
      exact Sum.Lex.inr_le_inr_iff.mpr (show OrderDual.toDual b ≤ OrderDual.toDual a from hab)
    · exact Sum.Lex.inl_le_inr _ _
    · exact (Sum.Lex.not_inr_le_inl h).elim
    · have hab : a ≤ b := Sum.Lex.inr_le_inr_iff.mp h
      exact Sum.Lex.inl_le_inl_iff.mpr (show OrderDual.ofDual b ≤ OrderDual.ofDual a from hab)
  neg_neg := by rintro (n | n) <;> rfl

private theorem no_glb_high (a : Gap) : ¬ IsGLB (Set.range high) a := by
  intro h
  rcases a with (n | n)
  · have hle : low (n + 1) ≤ low n := h.2 (by
      rintro _ ⟨m, rfl⟩
      exact Sum.Lex.inl_le_inr _ _)
    exact (Nat.not_succ_le_self n) (Sum.Lex.inl_le_inl_iff.mp hle)
  · let m : ℕ := OrderDual.ofDual n
    have hle : high m ≤ high (m + 1) := h.1 ⟨m + 1, rfl⟩
    have hdual : OrderDual.toDual m ≤ OrderDual.toDual (m + 1) := Sum.Lex.inr_le_inr_iff.mp hle
    exact (Nat.not_succ_le_self m) hdual

private theorem no_eval_gap (assignment : ℕ → ℕ) :
    ¬ ∃ a, (unaryModel 0 high).Eval gap (.all 0 (point (.var 0))) assignment a := by
  rintro ⟨a, f, hf, ha⟩
  have h : f = high := by
    funext m
    have hm := hf m
    change f m = high (Function.update assignment 0 m 0) at hm
    simpa only [Function.update_self] using hm
  exact no_glb_high a (h ▸ ha)

-- The atom can always be evaluated, but universal quantification across the gap is undefined.
example : ¬ (unaryModel 0 high).Safe gap := by
  intro s
  exact no_eval_gap (fun _ ↦ 0) (s (.all 0 (point (.var 0))) (fun _ ↦ 0))

-- The infimum of an empty set of successful evaluations must not turn undefinedness into truth.
example (a : Gap) : ¬ (unaryModel 0 high).Value gap (.all 0 (point (.var 0))) a :=
  (unaryModel 0 high).not_value_of_undefined gap _ (fun _ ↦ 0) (no_eval_gap _) a

end Cslib.Logic.FOL.NilpotentMinimum

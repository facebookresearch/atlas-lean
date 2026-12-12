/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.Propositional.OBDDProofSystems
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.FinCases

/-!
# Tests for OBDD-based proof systems

On one variable `x₀`, the formula `x₀ ∧ ¬x₀` has the OBDD(∧) proof of three lines: the diagrams
of the clauses `x₀` and `¬x₀` (three vertices each) and their join, the one-vertex diagram of the
constant false function. It has size `7` and is tree-like; soundness then shows the formula is
unsatisfiable.
-/

open Cslib.Logic.LegacyPL Cslib.Logic.LegacyPL.OBDDProof

namespace OBDDProofSystemsTests

private theorem acyclic_of_lt {n N : ℕ} {label : Fin N → Vertex n N}
    (h : ∀ u w, Edge label u w → u < w) (v : Fin N) : ¬ Relation.TransGen (Edge label) v v := by
  have hlt : ∀ a b, Relation.TransGen (Edge label) a b → a < b := by
    intro a b hab
    induction hab with
    | single hab => exact h _ _ hab
    | tail _ hbc ih => exact ih.trans (h _ _ hbc)
  exact fun hv => lt_irrefl _ (hlt v v hv)

private theorem isOrdered_of_sink_children {n : ℕ} (D : GraphBDD n) (π : Equiv.Perm (Fin n))
    (h : ∀ u w x lo hi, Edge D.label u w → D.label w ≠ .test x lo hi) : D.IsOrdered π := by
  intro u v x y lo hi lo' hi' huv _ hv
  obtain ⟨c, -, hc⟩ := Relation.TransGen.tail'_iff.mp huv
  exact absurd hv (h c v y lo' hi' hc)

/-- The diagram with one vertex, a sink labelled `b`. -/
def const (n : ℕ) (b : Bool) : GraphBDD n where
  size := 1
  label := fun _ => .sink b
  source := 0
  acyclic := acyclic_of_lt (by simp [Edge])
  source_iff := by simp [Edge, Fin.fin_one_eq_zero]

/-- The diagram of the literal `x₀` (for `b = true`) or `¬x₀` (for `b = false`): the source tests
`x₀`, with its `0`-edge to a sink labelled `!b` and its `1`-edge to a sink labelled `b`. -/
def lit (b : Bool) : GraphBDD 1 where
  size := 3
  label := ![.test 0 1 2, .sink (!b), .sink b]
  source := 0
  acyclic := acyclic_of_lt (by cases b <;> (unfold Edge; decide))
  source_iff := by cases b <;> (unfold Edge; decide)

theorem const_value (n : ℕ) (b : Bool) (σ : Fin n → Bool) : (const n b).value σ = b :=
  (const n b).value_eq_of_reaches (.sink rfl)

theorem lit_value (b : Bool) (σ : Fin 1 → Bool) : (lit b).value σ = (σ 0 == b) := by
  apply (lit b).value_eq_of_reaches
  refine .test rfl ?_
  cases h : σ 0 <;> cases b <;> exact .sink rfl

/-- The formula `x₀ ∧ ¬x₀`. -/
def contradiction : CNF := [[(0, true)], [(0, false)]]

/-- Its OBDD(∧) proof: the two clauses and their join. -/
def proof : Proof 1 where
  length := 3
  order := fun _ => Equiv.refl _
  diagram := ![lit true, lit false, const 1 false]
  rule := ![.clause, .clause, .join 0 1]

theorem proof_isRefutation : proof.IsRefutation Rules.join contradiction := by
  refine ⟨by simp [VarsBelow, contradiction], fun i => ?_, by decide, fun σ => ?_⟩
  swap
  · exact const_value 1 false σ
  have hext : ∀ σ : Fin 1 → Bool, extend σ 0 = σ 0 := fun σ => by simp [extend]
  fin_cases i
  · refine ⟨isOrdered_of_sink_children _ _ ?_, [(0, true)], by simp [contradiction], fun σ => ?_⟩
    · intro u w x lo hi ⟨x', lo', hi', hu, hw⟩
      simp only [proof, lit] at hu ⊢
      fin_cases u <;> simp at hu <;> obtain ⟨-, rfl, rfl⟩ := hu
      rcases hw with rfl | rfl <;> simp
    · simp only [proof]
      simp [lit_value, clauseValue, hext]
  · refine ⟨isOrdered_of_sink_children _ _ ?_, [(0, false)], by simp [contradiction], fun σ => ?_⟩
    · intro u w x lo hi ⟨x', lo', hi', hu, hw⟩
      simp only [proof, lit] at hu ⊢
      fin_cases u <;> simp at hu <;> obtain ⟨-, rfl, rfl⟩ := hu
      rcases hw with rfl | rfl <;> simp
    · simp only [proof]
      simp [lit_value, clauseValue, hext]
  · refine ⟨isOrdered_of_sink_children _ _ ?_, by decide, by decide, rfl, rfl, fun σ => ?_⟩
    · intro u w x lo hi ⟨x', lo', hi', hu, hw⟩
      simp [proof, const] at hu
    · simp only [proof]
      simp [lit_value, const_value]

example : proof.size = 7 := by
  show ∑ i : Fin 3, (proof.diagram i).size = 7
  simp [Fin.sum_univ_three, proof, lit, const]

example : proof.IsTreeLike := by
  unfold Proof.IsTreeLike
  decide

example : proof.HasOrder (Equiv.refl _) := fun _ => rfl

example : ¬ CNFSat contradiction := proof_isRefutation.not_cnfSat

end OBDDProofSystemsTests

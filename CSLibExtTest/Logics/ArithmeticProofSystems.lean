/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.Logics.ArithmeticProofSystems

/-!
# Tests for arithmetic proof systems

The formula `x + y` built with `+`, the same formula stored with its leaves in the other order,
three pairs of circuits that are not the same circuit (sides, gate labels and leaf labels
count), the circuit `(x + y) · x` that shares its leaf `x`, the circuit `x ⊕ x` whose gate reads
one leaf twice, two pre-circuits that are not circuits, $\mathbb P_f$ proofs that use the axioms
A1 and A2 and the rules R1 and R3, a one-line $\mathbb P_c$ proof by C1, and a two-line extended
$\mathbb P_f$ proof.
-/

set_option autoImplicit false

namespace Cslib.Logic.ArithmeticProofSystems.Tests

open Cslib.Complexity.Algebraic PreCircuit

private theorem evaluateNode_eq {R A B : Type} [Add R] [Sub R] [Mul R]
    (c : ArithmeticCircuit R A B) (input : A → R) (i : Fin c.size) :
    c.evaluateNode input i =
      (c.gate i).evaluate input (fun j => c.evaluateNode input ⟨j.val, j.isLt.trans i.isLt⟩) :=
  ArithmeticCircuit.evaluateNode.eq_1 c input i

/-! ## `x + y` -/

/-- `x + y` over `ℚ`, built with `+`: leaves `x, y` and one addition gate. -/
private def sumXY : PreCircuit ℚ (Fin 2) := leaf (.var 0) + leaf (.var 1)

/-- `y + x` over `ℚ`, built with `+`. -/
private def sumYX : PreCircuit ℚ (Fin 2) := leaf (.var 1) + leaf (.var 0)

example : sumXY.leaves = 2 ∧ sumXY.graph.size = 1 ∧ sumXY.size = 3 := ⟨rfl, rfl, rfl⟩

example : sumXY.IsFormula := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide

/-- No directed path in `x + y` has two edges. -/
private theorem sumXY_no_long_path (u v w : sumXY.Node) (huv : sumXY.Edge u v)
    (hvw : sumXY.Edge v w) : False := by
  revert u v w
  unfold Edge
  decide

example : sumXY.depth = 1 := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨fun t => if t = 0 then .inl ⟨0, by decide⟩ else .inr ⟨0, by decide⟩, ?_⟩, ?_⟩
  · intro t
    fin_cases t
    exact ⟨⟨0, by decide⟩, .left, rfl, by decide⟩
  · rintro k ⟨p, hp⟩
    by_contra hk
    exact sumXY_no_long_path _ _ (p ⟨2, by omega⟩) (hp ⟨0, by omega⟩) (hp ⟨1, by omega⟩)

/-- `x + y` stored with leaf 0 labelled `y` and leaf 1 labelled `x`. -/
private def sumXYSwapped : PreCircuit ℚ (Fin 2) where
  leaves := 2
  label := ![.var 1, .var 0]
  graph :=
    { size := 1
      gate := fun _ => .add (.input 1) (.input 0)
      output := fun _ => .node 0 }

example : sumXYSwapped.IsFormula := by
  refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide

example : sumXYSwapped.poly = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  unfold poly ArithmeticCircuit.evaluate
  rw [show (sumXYSwapped.graphOver (MvPolynomial (Fin 2) ℚ)).output () =
    .node ⟨0, Nat.one_pos⟩ from rfl]
  simp only [ArithmeticOperand.evaluate]
  rw [evaluateNode_eq]
  rfl

/-- The renumbering of `sumXYSwapped` into `sumXY`: the leaves trade places. -/
private def swapLeaves : sumXYSwapped.Node → sumXY.Node
  | .inl l => .inl ⟨1 - l.val, Nat.lt_of_le_of_lt (Nat.sub_le 1 l.val) (by decide)⟩
  | .inr i => .inr ⟨i.val, lt_of_lt_of_eq i.isLt (by decide)⟩

example : sumXYSwapped.Isomorphic sumXY :=
  ⟨swapLeaves, by unfold IsEmbedding; decide, by decide, by decide⟩

/-- A1 relates the two presentations of `x + y` in one line. -/
example : PfProves sumXYSwapped sumXY := by
  refine ⟨[(sumXYSwapped, sumXY)], ⟨⟨?_, ?_⟩, rfl⟩⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    constructor <;> refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide
  · intro earlier later e h
    rcases earlier with _ | ⟨x, earlier⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a1 ⟨swapLeaves, by unfold IsEmbedding; decide, by decide, by decide⟩)
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.symm (by simp)

/-! ## Sides and labels count -/

/-- `x + y` and `y + x` are not the same circuit: renumbering keeps the sides of edges. -/
example : ¬ sumXY.Isomorphic sumYX := by
  unfold Isomorphic IsEmbedding
  decide

/-- `x + y` and `x · y` are not the same circuit: renumbering keeps the labels of gates. -/
example : ¬ sumXY.Isomorphic (leaf (.var 0) * leaf (.var 1)) := by
  unfold Isomorphic IsEmbedding
  decide

/-- `x + x` and `x + y` are not the same circuit: renumbering keeps the labels of leaves. -/
example : ¬ (leaf (.var 0) + leaf (.var 0) : PreCircuit ℚ (Fin 2)).Isomorphic sumXY := by
  unfold Isomorphic IsEmbedding
  decide

/-! ## Axioms and rules -/

/-- A2 proves `x + y = y + x` in one line, a proof of size 6. -/
example : IsPfProofOf [(sumXY, sumYX)] sumXY sumYX ∧ proofSize [(sumXY, sumYX)] = 6 ∧
    numLines [(sumXY, sumYX)] = 1 := by
  refine ⟨⟨⟨?_, ?_⟩, rfl⟩, rfl, rfl⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    constructor <;> refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide
  · intro earlier later e h
    rcases earlier with _ | ⟨x, earlier⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a2 _ _)
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.symm (by simp)

/-- A2, then R1: a two-line proof of `y + x = x + y`, of size 12. -/
example : IsPfProofOf [(sumXY, sumYX), (sumYX, sumXY)] sumYX sumXY ∧
    proofSize [(sumXY, sumYX), (sumYX, sumXY)] = 12 ∧
    numLines [(sumXY, sumYX), (sumYX, sumXY)] = 2 := by
  refine ⟨⟨⟨?_, ?_⟩, rfl⟩, rfl, rfl⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> constructor <;> refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide
  · intro earlier later e h
    rcases earlier with _ | ⟨x, _ | ⟨y, earlier⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a2 _ _)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, -⟩ := h
      exact .inr (.r1 (List.mem_singleton.2 rfl))
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.2.symm (by simp)

/-- A2, A1, then R3: from `y + x = x + y` and `x = x`, a proof of `(y + x) + x = (x + y) + x`. -/
example : PfProves (sumYX + leaf (.var 0)) (sumXY + leaf (.var 0)) := by
  refine ⟨[(sumYX, sumXY), (leaf (.var 0), leaf (.var 0)),
    (sumYX + leaf (.var 0), sumXY + leaf (.var 0))], ⟨⟨?_, ?_⟩, rfl⟩⟩
  · intro e he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl <;> constructor <;> refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide
  · intro earlier later e h
    rcases earlier with _ | ⟨a, _ | ⟨b, _ | ⟨c, earlier⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inl (.a2 _ _)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact .inl (.a1 ⟨id, ⟨Function.injective_id, fun l => ⟨l, rfl, rfl⟩, fun i => i.elim0⟩,
        Function.surjective_id, rfl⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, -⟩ := h
      exact .inr (.r3 (by simp) (by simp))
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.2.2.symm (by simp)

/-! ## Shared nodes -/

/-- `(x + y) · x` with one leaf `x` read by both gates. -/
private def sharedX : PreCircuit ℚ (Fin 2) where
  leaves := 2
  label := ![.var 0, .var 1]
  graph :=
    { size := 2
      gate := fun i => match i with
        | ⟨0, _⟩ => .add (.input 0) (.input 1)
        | ⟨1, _⟩ => .mul (.node ⟨0, Nat.one_pos⟩) (.input 0)
      output := fun _ => .node 1 }

example : sharedX.IsCircuit ∧ ¬ sharedX.IsFormula := by
  refine ⟨⟨by decide, by decide⟩, fun h => ?_⟩
  have := h.2 (.inl ⟨0, by decide⟩) (by decide)
  revert this
  decide

example : sharedX.size = 4 := rfl

example : sharedX.poly = (MvPolynomial.X 0 + MvPolynomial.X 1) * MvPolynomial.X 0 := by
  unfold poly ArithmeticCircuit.evaluate
  rw [show (sharedX.graphOver (MvPolynomial (Fin 2) ℚ)).output () =
    .node ⟨1, by decide⟩ from rfl]
  simp only [ArithmeticOperand.evaluate]
  rw [evaluateNode_eq]
  change ArithmeticCircuit.evaluateNode _ _ ⟨0, by decide⟩ * MvPolynomial.X 0 = _
  rw [evaluateNode_eq]
  rfl

/-- `x ⊕ x`: one leaf `x`, and an addition gate whose two operands both name it. -/
private def doubleX : PreCircuit ℚ (Fin 1) where
  leaves := 1
  label := fun _ => .var 0
  graph :=
    { size := 1
      gate := fun _ => .add (.input 0) (.input 0)
      output := fun _ => .node 0 }

example : doubleX.IsCircuit ∧ ¬ doubleX.IsFormula ∧
    doubleX.outDegree (.inl ⟨0, Nat.one_pos⟩) = 2 := by
  refine ⟨⟨by decide, by decide⟩, fun h => ?_, by decide⟩
  have := h.2 (.inl ⟨0, Nat.one_pos⟩) (by decide)
  revert this
  decide

example : doubleX.poly = MvPolynomial.X 0 + MvPolynomial.X 0 := by
  unfold poly ArithmeticCircuit.evaluate
  rw [show (doubleX.graphOver (MvPolynomial (Fin 1) ℚ)).output () =
    .node ⟨0, Nat.one_pos⟩ from rfl]
  simp only [ArithmeticOperand.evaluate]
  rw [evaluateNode_eq]
  rfl

/-- The leaf of `doubleX` is the subcircuit `x` at that leaf. -/
private theorem doubleX_subcircuit :
    doubleX.IsSubcircuitAt (.inl ⟨0, Nat.one_pos⟩) (leaf (.var 0)) := by
  refine ⟨fun _ => .inl ⟨0, Nat.one_pos⟩, by unfold IsEmbedding; decide, rfl, ?_⟩
  rintro (l | i)
  · have hl : l = ⟨0, Nat.one_pos⟩ := by revert l; decide
    subst hl
    exact ⟨fun _ => .refl, fun _ => ⟨.inl ⟨0, Nat.one_pos⟩, rfl⟩⟩
  · refine ⟨fun ⟨_, h⟩ => (Sum.inl_ne_inr h).elim, fun h => ?_⟩
    rcases h.cases_tail with h | ⟨c, -, ⟨j, b, hj, -⟩⟩
    · exact (Sum.inl_ne_inr h).elim
    · exact (Sum.inl_ne_inr hj).elim

/-- C1 gives `x ⊕ x = x + x`, and the one-line proof is a $\mathbb P_c$ proof. -/
example : PcProves doubleX (leaf (.var 0) + leaf (.var 0)) := by
  have hjoin : doubleX.IsJoin .plus (leaf (.var 0)) (leaf (.var 0)) :=
    ⟨⟨0, Nat.one_pos⟩, .inl ⟨0, Nat.one_pos⟩, .inl ⟨0, Nat.one_pos⟩, rfl, rfl, by decide,
      by decide, doubleX_subcircuit, doubleX_subcircuit⟩
  refine ⟨[(doubleX, leaf (.var 0) + leaf (.var 0))], ⟨⟨?_, ?_⟩, rfl⟩⟩
  · intro e he
    simp only [List.mem_singleton] at he
    subst he
    constructor <;> exact ⟨by decide, by decide⟩
  · intro earlier later e h
    rcases earlier with _ | ⟨x, earlier⟩
    · simp only [List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      exact .inr (.inl (.c1 hjoin))
    · simp only [List.cons_append, List.cons.injEq] at h
      exact absurd h.2.symm (by simp)

/-! ## Pre-circuits that are not circuits -/

/-- A leaf that no gate reads, beside the output leaf: two nodes of out-degree zero. -/
private def unusedLeaf : PreCircuit ℚ (Fin 2) where
  leaves := 2
  label := ![.var 0, .var 1]
  graph :=
    { size := 0
      gate := fun i => i.elim0
      output := fun _ => .input 0 }

example : ¬ unusedLeaf.IsCircuit := by
  intro h
  have := (h.2 (.inl ⟨1, by decide⟩)).1
  revert this
  decide

/-- A subtraction gate has neither label $+$ nor $\times$. -/
private def diffXY : PreCircuit ℚ (Fin 2) where
  leaves := 2
  label := ![.var 0, .var 1]
  graph :=
    { size := 1
      gate := fun _ => .sub (.input 0) (.input 1)
      output := fun _ => .node 0 }

example : ¬ diffXY.IsCircuit := fun h => h.1 ⟨0, Nat.one_pos⟩ rfl

/-! ## Extended proofs -/

/-- `z₀ = x`, then `x = x`: an extended $\mathbb P_f$ proof of `x = x`. -/
private def extProof : List (Equation ℚ (Fin 1 ⊕ ℕ)) :=
  [(leaf (.var (.inr 0)), leaf (.var (.inl 0))), (leaf (.var (.inl 0)), leaf (.var (.inl 0)))]

example : IsExtPfProofOf extProof (leaf (.var 0)) (leaf (.var 0)) := by
  refine ⟨⟨?_, ?_, ?_⟩, rfl⟩
  · intro e he
    simp only [extProof, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl <;> constructor <;> refine ⟨⟨by decide, ?_⟩, ?_⟩ <;> decide
  · intro earlier later e h
    rcases earlier with _ | ⟨x, _ | ⟨y, earlier⟩⟩
    · simp only [extProof, List.nil_append, List.cons.injEq] at h
      obtain ⟨rfl, -⟩ := h
      refine .inr (.inr ⟨0, _, rfl, ?_, ?_⟩)
      · rintro ⟨l, hl⟩
        simp [leaf] at hl
      · simp
    · simp only [extProof, List.cons_append, List.nil_append, List.cons.injEq] at h
      obtain ⟨-, rfl, -⟩ := h
      exact .inl (.a1 ⟨id, ⟨Function.injective_id, fun l => ⟨l, rfl, rfl⟩, fun i => i.elim0⟩,
        Function.surjective_id, rfl⟩)
    · simp only [extProof, List.cons_append, List.cons.injEq] at h
      exact absurd h.2.2.symm (by simp)
  · intro e he i
    simp only [extProof, List.getLast?_cons_cons, List.getLast?_singleton,
      Option.mem_def, Option.some.injEq] at he
    subst he
    constructor <;> rintro ⟨l, hl⟩ <;> simp [leaf] at hl

/-- An extension variable that already occurs cannot be introduced again. -/
example : ¬ ExtensionAxiom [(leaf (.var (.inr 0)), leaf (.var (.inl 0)))]
    ((leaf (.var (.inr 0)) : PreCircuit ℚ (Fin 1 ⊕ ℕ)), leaf (.var (.inl 0))) := by
  rintro ⟨i, Fᵢ, he, -, hearlier⟩
  have h1 : (leaf (.var (.inr 0)) : PreCircuit ℚ (Fin 1 ⊕ ℕ)) = leaf (.var (.inr i)) :=
    congrArg Prod.fst he
  have hm : (leaf (.var (.inr i)) : PreCircuit ℚ (Fin 1 ⊕ ℕ)).Mentions (.inr i) :=
    ⟨⟨0, Nat.one_pos⟩, rfl⟩
  rw [← h1] at hm
  exact (hearlier _ (List.mem_singleton.2 rfl)).1 hm

end Cslib.Logic.ArithmeticProofSystems.Tests

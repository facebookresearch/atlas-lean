/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import CSLibExt.QuantumInformation.GraphState

/-!
# Tests of graph states on an edge

These examples specialize `WantedExt.QuantumInformation.GraphStateWanted.graphState_stabilizer`
to `CSLibExtTest.QuantumInformation.GraphState.edgeGraph`, the graph on two adjacent vertices.
They check the tableau coordinates, products and independence of its generators, the subgroup
order and exclusion of negative identity, the fixed line and normalization, both eigenvalue
signs, and uniqueness of coefficients in its joint eigenbasis.

Source: M. Hein, J. Eisert and H. J. Briegel, *Multiparty entanglement in graph states*, Phys. Rev.
A 69 (2004), 062311, [arXiv:quant-ph/0307130](https://arxiv.org/abs/quant-ph/0307130), §II.B,
equations (5)–(10) and the text following (7) on the joint eigenbasis.
-/

open scoped Matrix
open Cslib.CodingTheory Cslib.StabilizerGroupWanted
open WantedExt.QuantumInformation.GraphStateWanted

namespace CSLibExtTest.QuantumInformation.GraphState

private def edgeGraph : SimpleGraph (Fin 2) := ⊤

private instance : DecidableRel edgeGraph.Adj :=
  inferInstanceAs (DecidableRel (⊤ : SimpleGraph (Fin 2)).Adj)

example : (graphTableau edgeGraph).row 0 = ⟨0, Pi.single 0 1, Pi.single 1 1⟩ ∧
    (graphTableau edgeGraph).row 1 = ⟨0, Pi.single 1 1, Pi.single 0 1⟩ := by
  have hrow := (graphState_stabilizer edgeGraph).1
  constructor
  · rw [hrow]
    apply PauliGroup.ext
    · rfl
    · rfl
    · funext b
      fin_cases b <;> simp [edgeGraph]
  · rw [hrow]
    apply PauliGroup.ext
    · rfl
    · rfl
    · funext b
      fin_cases b <;> simp [edgeGraph]

example : (graphCorr edgeGraph 0 * graphCorr edgeGraph 1) ^ 2 = 1 := by
  have h := graphState_stabilizer edgeGraph
  rw [(h.2.2.1 0 1).mul_pow, pow_two, pow_two, h.2.1 0, h.2.1 1, one_mul]

example (c₀ c₁ : ZMod 2)
    (h : c₀ • (graphCorr edgeGraph 0).vec + c₁ • (graphCorr edgeGraph 1).vec = 0) :
    c₀ = 0 ∧ c₁ = 0 := by
  have hind := (graphState_stabilizer edgeGraph).2.2.2.1
  have hc : ∑ a : Fin 2, (![c₀, c₁] : Fin 2 → ZMod 2) a • (graphCorr edgeGraph a).vec = 0 := by
    simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] using h
  have hall := Fintype.linearIndependent_iff.mp hind ![c₀, c₁] hc
  exact ⟨hall 0, hall 1⟩

example : Nat.card ↥(Subgroup.closure (Set.range (graphCorr edgeGraph))) = 4 ∧
    (⟨2, 0, 0⟩ : PauliGroup 2) ∉ Subgroup.closure (Set.range (graphCorr edgeGraph)) := by
  have h := graphState_stabilizer edgeGraph
  exact ⟨h.2.2.2.2.2.1, h.2.2.2.2.1.2⟩

example : (graphTableau edgeGraph).stateSpace = ℂ ∙ graphStateVec edgeGraph ∧
    ∑ u, Complex.normSq (graphStateVec edgeGraph u) = 1 := by
  have h := graphState_stabilizer edgeGraph
  exact ⟨h.2.2.2.2.2.2.1.trans h.2.2.2.2.2.2.2.1.2.2,
    h.2.2.2.2.2.2.2.1.2.1⟩

example : (graphCorr edgeGraph 0).toMatrix *ᵥ graphZFlipVec edgeGraph 0 =
    graphZFlipVec edgeGraph 0 := by
  have h := (graphState_stabilizer edgeGraph).2.2.2.2.2.2.2.2.1 0 0
  simpa using h

example : (graphCorr edgeGraph 0).toMatrix *ᵥ graphZFlipVec edgeGraph (Pi.single 0 1) =
    -graphZFlipVec edgeGraph (Pi.single 0 1) := by
  have h := (graphState_stabilizer edgeGraph).2.2.2.2.2.2.2.2.1 (Pi.single 0 1) 0
  simpa [ZMod.val_one] using h

example (c : (Fin 2 → ZMod 2) → ℂ)
    (h : ∑ μ, c μ • graphZFlipVec edgeGraph μ = 0) : ∀ μ, c μ = 0 := by
  obtain ⟨B, hB⟩ := (graphState_stabilizer edgeGraph).2.2.2.2.2.2.2.2.2
  have hind : LinearIndependent ℂ (graphZFlipVec edgeGraph) := by
    simpa only [funext hB] using B.linearIndependent
  exact Fintype.linearIndependent_iff.mp hind c h

end CSLibExtTest.QuantumInformation.GraphState

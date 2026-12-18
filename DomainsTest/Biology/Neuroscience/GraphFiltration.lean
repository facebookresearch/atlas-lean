/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import all Domains.Biology.Neuroscience.GraphFiltration
import all Domains.Biology.Neuroscience.BettiMonotonicity
import Batteries.Tactic.Lint

open WantedExt.Biology.GraphFiltrationWanted MathlibExt.Topology.TDA

-- A negative weight on the only diagonal pair is allowed; there is never an edge.
example (ε : ℝ) (hε : 0 ≤ ε) : binaryNetwork (fun _ : Sym2 (Fin 1) => -4) ε = ⊥ := by
  have hp (e : Sym2 (Fin 1)) (he : ¬e.IsDiag) : (0 : ℝ) < -4 := by
    induction e using Sym2.inductionOn with
    | hf x y => exact (he (Sym2.mk_isDiag_iff.mpr (Subsingleton.elim x y))).elim
  obtain ⟨_, _, _, _, _, _, hs, _⟩ := graph_filtration_and_betti_curves (fun _ => -4) hp
  exact (hs (by decide)).2 ε hε

-- An edge of weight one connects the two vertices strictly before the breakpoint, not at it.
example (ε : ℝ) : bettiCurve (fun _ : Sym2 (Fin 2) => 1) 0 ε = if ε < 1 then 1 else 2 := by
  let w : Sym2 (Fin 2) → ℝ := fun _ => 1
  obtain ⟨_, _, _, _, _, hβ, _, _⟩ := graph_filtration_and_betti_curves w (fun _ _ => zero_lt_one)
  change betti (graphComplex (binaryNetwork w ε)) 0 = _
  rw [(hβ _).1]
  split_ifs with h
  · have hg : binaryNetwork w ε = ⊤ := by ext x y; simp [binaryNetwork, w, h]
    rw [hg]
    exact SimpleGraph.card_connectedComponent_eq_one_iff.mpr SimpleGraph.connected_top
  · have hg : binaryNetwork w ε = ⊥ := by ext x y; simp [binaryNetwork, w, h]
    rw [hg]
    let G : SimpleGraph (Fin 2) := ⊥
    have hi : Function.Injective G.connectedComponentMk :=
      fun _ _ he => SimpleGraph.reachable_bot.mp (SimpleGraph.ConnectedComponent.exact he)
    have hs : Function.Surjective G.connectedComponentMk := fun c => c.ind fun v => ⟨v, rfl⟩
    exact (Nat.card_congr (Equiv.ofBijective _ ⟨hi, hs⟩)).symm.trans (by simp)

-- On two vertices the one positive edge weight must be the only deletion level.
example (w : Sym2 (Fin 2) → ℝ) (hp : ∀ e : Sym2 (Fin 2), ¬e.IsDiag → 0 < w e) :
    ∃ t : ℝ, 0 < t ∧ binaryNetwork w t = ⊥ ∧
      ∀ ε ∈ Set.Ico (0 : ℝ) t, binaryNetwork w ε = ⊤ := by
  have hc : Fintype.card {e : Sym2 (Fin 2) // ¬e.IsDiag} = 1 := by
    rw [Sym2.card_subtype_not_diag, Fintype.card_fin]; decide
  have hinj : Set.InjOn w {e : Sym2 (Fin 2) | ¬e.IsDiag} := fun e he f hf _ =>
    congrArg Subtype.val (Fintype.card_le_one_iff.mp hc.le ⟨e, he⟩ ⟨f, hf⟩)
  obtain ⟨_, _, _, htop, _, _, _, hsort⟩ := graph_filtration_and_betti_curves w hp
  obtain ⟨_, level, h0, hm, _, _, _, hend, hint, _, _, _⟩ := hsort hinj
  refine ⟨level (Fin.last 1), ?_, hend, ?_⟩
  · rw [← h0]
    exact hm (by decide : (0 : Fin 2) < Fin.last 1)
  · intro ε hε
    calc
      binaryNetwork w ε = binaryNetwork w (level 0) := hint (0 : Fin 1) ε (h0.symm ▸ hε.1) hε.2
      _ = ⊤ := by rw [h0, htop]

#print axioms WantedExt.Biology.GraphFiltrationWanted.graph_filtration_and_betti_curves
#lint only unusedArguments in Domains.Biology.Neuroscience.GraphFiltration
#lint only unusedArguments in Domains.Biology.Neuroscience.BettiMonotonicity

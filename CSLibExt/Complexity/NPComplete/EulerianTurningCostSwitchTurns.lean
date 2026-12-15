/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.EulerianTurningCostSwitchTrace
public import MathlibExt.Combinatorics.SimpleGraph.EulerianTransitionGraph

/-!
# Transition systems within the apex network

At each internal layer, pair the incoming wire segment with the outgoing segment given by
that layer's selected permutation. The permutation preserves layer vertices and is injective,
so this gives exactly one pair at every incidence. Input and output terminals are handled
separately when attaching the network.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork

open SimpleGraph SimpleGraph.EdgeIndexedMultigraph

variable {n : ℕ} (S : SwitchNetwork n)

/-- The unordered pair for one incoming segment and its selected outgoing segment. -/
def selectedLayerPair (k : Fin S.schedule.length) (active : Bool) (i : Fin n) : Sym2 S.Edge :=
  s((k.castSucc, i), (k.succ, switchPerm (S.schedule.get k) active i))

/-- The selected turns at one layer vertex, including one turn for each incoming wire there. -/
def selectedLayerTurns (k : Fin S.schedule.length) (active : Bool) (w : Fin n) :
    Finset (Sym2 S.Edge) :=
  ((Finset.univ : Finset (Fin n)).filter fun i =>
    S.representative k i = S.representative k w).image (S.selectedLayerPair k active)

private theorem mem_selectedLayerPair_iff (k : Fin S.schedule.length) (active : Bool)
    (i : Fin n) (e : S.Edge) : e ∈ S.selectedLayerPair k active i ↔
      (e.1.val = k.val ∧ e.2 = i) ∨
        (e.1.val = k.val + 1 ∧ e.2 = switchPerm (S.schedule.get k) active i) := by
  rw [selectedLayerPair, Sym2.mem_iff]
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h, ht⟩ | ⟨h, ht⟩)
    · exact Or.inl (Prod.ext (Fin.ext h) ht)
    · exact Or.inr (Prod.ext (Fin.ext h) ht)

/-- At an interior layer vertex the selected turns are a transition system. -/
theorem selectedLayerTurns_isTransitionSystem (k : Fin S.schedule.length) (active : Bool)
    (w : Fin n) : S.graph.IsTransitionSystem (S.layer k w) (S.selectedLayerTurns k active w) := by
  let perm := switchPerm (S.schedule.get k) active
  let T := S.selectedLayerTurns k active w
  have hinT (i : Fin n) : S.selectedLayerPair k active i ∈ T ↔
      ∃ j, S.representative k j = S.representative k w ∧
        S.selectedLayerPair k active j = S.selectedLayerPair k active i := by
    change S.selectedLayerPair k active i ∈ S.selectedLayerTurns k active w ↔ _
    simp only [selectedLayerTurns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  have hextract {t : Sym2 S.Edge} (ht : t ∈ T) :
      ∃ i, S.representative k i = S.representative k w ∧ S.selectedLayerPair k active i = t := by
    change t ∈ S.selectedLayerTurns k active w at ht
    simpa only [selectedLayerTurns, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      using ht
  refine ⟨fun t ht => ?_, fun e he => ?_⟩
  · obtain ⟨i, hrep, rfl⟩ := hextract ht
    have hvertex : S.layer k i = S.layer k w := S.layer_eq_iff.mpr ⟨rfl, hrep⟩
    have hinc := S.switchTurn_inc k active i
    rw [hvertex] at hinc
    have hne : ((k.castSucc, i) : S.Edge) ≠ (k.succ, perm i) := by
      intro h
      have hgap := congrArg (fun e : S.Edge => e.1.val) h
      change k.val = k.val + 1 at hgap
      omega
    exact ⟨_, _, rfl, hne, hinc.1, hinc.2⟩
  · obtain ⟨hgap, hrep⟩ := (S.graph_inc_layer_iff k w e).mp he
    have hchoice : ∃ i, S.representative k i = S.representative k w ∧
        e ∈ S.selectedLayerPair k active i := by
      rcases hgap with hg | hg
      · exact ⟨e.2, hrep, (S.mem_selectedLayerPair_iff k active e.2 e).mpr (Or.inl ⟨hg, rfl⟩)⟩
      · let i := perm.symm e.2
        have hi : perm i = e.2 := perm.apply_symm_apply e.2
        refine ⟨i, ?_, (S.mem_selectedLayerPair_iff k active i e).mpr (Or.inr ⟨hg, hi.symm⟩)⟩
        exact (S.representative_switchPerm k active i).symm.trans (congrArg _ hi |>.trans hrep)
    obtain ⟨i, hri, hei⟩ := hchoice
    refine ⟨S.selectedLayerPair k active i, ⟨(hinT i).mpr ⟨i, hri, rfl⟩, hei⟩, ?_⟩
    intro t ht
    obtain ⟨j, -, rfl⟩ := hextract ht.1
    have hi := (S.mem_selectedLayerPair_iff k active i e).mp hei
    have hj := (S.mem_selectedLayerPair_iff k active j e).mp ht.2
    have hji : j = i := by
      rcases hi with ⟨hgi, hi⟩ | ⟨hgi, hi⟩ <;> rcases hj with ⟨hgj, hj⟩ | ⟨hgj, hj⟩
      · exact hj.symm.trans hi
      · omega
      · omega
      · exact perm.injective (hj.symm.trans hi)
    rw [hji]

end MetaMathlibExt.Complexity.NPComplete.EulerianTurningCost.SwitchNetwork

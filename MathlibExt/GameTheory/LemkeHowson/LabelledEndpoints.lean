/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.LemkeHowson.Interface
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Set.Card

/-!
# Reachable endpoint and global parity of completely labelled configurations

For a finite `LabeledGraphPair` and a missing label `k`, the configuration graph
`P.configGraph k` has degree one at completely labelled configurations and degree two
elsewhere. Hence, from any configuration representing `P.artificial`, there is a distinct
completely labelled configuration reachable in `P.configGraph k`, and apart from the
artificial configuration the completely labelled configurations for `k` are odd in number.

The abstract results here adapt the configuration-graph argument in Pritchard, CO 456 Notes 3
(2008), §1, proof of Claim 1 and the paragraph preceding Corollary 1.
-/

namespace MathlibExt.GameTheory.LemkeHowson

namespace LabeledGraphPair

variable {K V₁ V₂ : Type*} [Fintype K] [DecidableEq K] {m n : ℕ}
variable (P : LabeledGraphPair K V₁ V₂ m n)

/-- Odd degree from a completely labelled configuration. -/
private theorem odd_degree_of_isCompletelyLabeled (k : K)
    (v : P.configurations k) [Fintype (((P.configGraph k).neighborSet v))]
    (h : P.IsCompletelyLabeled (v : V₁ × V₂)) :
    Odd ((P.configGraph k).degree v) := by
  have h1 := (P.degree_configGraph_eq_one_iff k v).mpr h
  rw [h1]
  exact odd_one

/-- Non-odd degree from a configuration that is not completely labelled. -/
private theorem not_odd_degree_of_not_isCompletelyLabeled (k : K)
    (v : P.configurations k) [Fintype (((P.configGraph k).neighborSet v))]
    (h : ¬ P.IsCompletelyLabeled (v : V₁ × V₂)) :
    ¬ Odd ((P.configGraph k).degree v) := by
  have h2 := (P.degree_configGraph_eq_two_iff k v).mpr h
  rw [h2]
  decide

variable [Finite V₁] [Finite V₂]

/-- **Global parity.** Derived here for the abstract graph pair from the counting argument preceding
Pritchard’s Corollary 1. For finite vertex types and a missing label `k`, apart from the artificial
configuration, the completely labelled configurations for `k` are odd in number. -/
public theorem odd_ncard_completelyLabeled_diff_artificial (k : K) :
    Odd {v : P.configurations k |
      (v : V₁ × V₂) ≠ P.artificial ∧ P.IsCompletelyLabeled (v : V₁ × V₂)}.ncard := by
  classical
  let : Fintype (P.configurations k) := Fintype.ofFinite _
  let a : P.configurations k :=
    ⟨P.artificial,
      LabeledGraphPair.IsCompletelyLabeled.mem_configurations (P := P)
        (c := P.artificial) P.label_artificial k⟩
  have hdeg : (P.configGraph k).degree a = 1 :=
    P.degree_configGraph_artificial k a rfl
  have ha : Odd ((P.configGraph k).degree a) := hdeg ▸ odd_one
  have hodd := (P.configGraph k).odd_card_odd_degree_vertices_ne a ha
  rw [Set.ncard_eq_toFinset_card']
  convert hodd using 2
  ext v
  simp only [Set.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨hne_val, hCL⟩
    refine ⟨?_, P.odd_degree_of_isCompletelyLabeled k v hCL⟩
    intro heq
    apply hne_val
    have hvv := congrArg Subtype.val heq
    simpa [a] using hvv
  · rintro ⟨hne, hoddv⟩
    refine ⟨?_, ?_⟩
    · intro hval
      apply hne
      apply Subtype.ext
      change (v : V₁ × V₂) = ((a : P.configurations k) : V₁ × V₂)
      rw [hval]
    · by_contra hc
      exact P.not_odd_degree_of_not_isCompletelyLabeled k v hc hoddv

/-- **Reachable endpoint.** Derived here for the abstract graph pair from the path argument in
Pritchard’s proof of Claim 1. For finite vertex types and a missing label `k`, from any
configuration representing `P.artificial`, there is a distinct completely labelled configuration
reachable in `P.configGraph k`. -/
public theorem exists_ne_reachable_completelyLabeled (k : K)
    (a : P.configurations k) (ha : (a : V₁ × V₂) = P.artificial) :
    ∃ z : P.configurations k,
      z ≠ a ∧ (P.configGraph k).Reachable a z ∧
        P.IsCompletelyLabeled (z : V₁ × V₂) := by
  classical
  let : Fintype (P.configurations k) := Fintype.ofFinite _
  let C : (P.configGraph k).ConnectedComponent :=
    (P.configGraph k).connectedComponentMk a
  let H : SimpleGraph (P.configurations k) := C.toSimpleGraph.spanningCoe
  have ha_mem : a ∈ C.supp := rfl
  have hset_of_mem : ∀ v : P.configurations k, v ∈ C.supp →
      H.neighborSet v = (P.configGraph k).neighborSet v := by
    intro v hv
    ext w
    simp only [SimpleGraph.mem_neighborSet]
    constructor
    · intro h
      have h' : C.toSimpleGraph.spanningCoe.Adj v w := h
      rw [SimpleGraph.ConnectedComponent.adj_spanningCoe_toSimpleGraph] at h'
      exact h'.2
    · intro h
      have h' : C.toSimpleGraph.spanningCoe.Adj v w := by
        rw [SimpleGraph.ConnectedComponent.adj_spanningCoe_toSimpleGraph]
        exact ⟨hv, h⟩
      exact h'
  have hempty_of_not_mem : ∀ v : P.configurations k, v ∉ C.supp →
      H.neighborSet v = ∅ := by
    intro v hv
    ext w
    simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro h
    have h' : C.toSimpleGraph.spanningCoe.Adj v w := h
    rw [SimpleGraph.ConnectedComponent.adj_spanningCoe_toSimpleGraph] at h'
    exact hv h'.1
  have hdegH_a : H.degree a = 1 := by
    have hset := hset_of_mem a ha_mem
    have hG : (P.configGraph k).degree a = 1 :=
      P.degree_configGraph_artificial k a ha
    have e1 : H.degree a = (H.neighborSet a).ncard :=
      (SimpleGraph.ncard_neighborSet H a).symm
    have e2 : (P.configGraph k).degree a = ((P.configGraph k).neighborSet a).ncard :=
      (SimpleGraph.ncard_neighborSet _ a).symm
    rw [e1, hset, ← e2, hG]
  have hoddH_a : Odd (H.degree a) := hdegH_a ▸ odd_one
  obtain ⟨w, hne, hoddH_w⟩ :=
    H.exists_ne_odd_degree_of_exists_odd_degree a hoddH_a
  have hw_mem : w ∈ C.supp := by
    by_contra hw
    have hset := hempty_of_not_mem w hw
    have hdeg0 : H.degree w = 0 := by
      have e : H.degree w = (H.neighborSet w).ncard :=
        (SimpleGraph.ncard_neighborSet H w).symm
      rw [e, hset]
      exact Set.ncard_empty _
    exact (by decide : ¬ Odd 0) (hdeg0 ▸ hoddH_w)
  have hdeg_eq : H.degree w = (P.configGraph k).degree w := by
    have e1 : H.degree w = (H.neighborSet w).ncard :=
      (SimpleGraph.ncard_neighborSet H w).symm
    have e2 : (P.configGraph k).degree w =
        (((P.configGraph k).neighborSet w)).ncard :=
      (SimpleGraph.ncard_neighborSet _ w).symm
    rw [e1, hset_of_mem w hw_mem, ← e2]
  have hoddG_w : Odd ((P.configGraph k).degree w) := hdeg_eq ▸ hoddH_w
  have hCL : P.IsCompletelyLabeled (w : V₁ × V₂) := by
    by_contra hc
    have h2 : (P.configGraph k).degree w = 2 :=
      (P.degree_configGraph_eq_two_iff k w).mpr hc
    exact (by decide : ¬ Odd 2) (h2 ▸ hoddG_w)
  refine ⟨w, hne, ?_, hCL⟩
  exact C.reachable_of_mem_supp ha_mem hw_mem

end LabeledGraphPair

end MathlibExt.GameTheory.LemkeHowson

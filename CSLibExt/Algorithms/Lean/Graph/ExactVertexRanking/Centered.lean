/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.ExactVertexRanking
public import MathlibExt.Combinatorics.SimpleGraph.CenteredColoring
import Mathlib.Data.Fintype.Powerset

/-!
# Ordered rankings and centered colorings

A ranking's highest color occurs just once on each connected induced subgraph. A centered
coloring requires some uniquely occurring color there, without fixing an order. Repeatedly
removing such a vertex gives a ranking with no more colors; this compares minima and does not
claim that assigning an arbitrary order to the given colors makes that coloring a ranking.
-/

public section

namespace Cslib.Algorithms.Lean.ExactVertexRanking

open Finset SimpleGraph MetaMathlibExt.Complexity.NPComplete.VertexRanking

variable {n : ℕ} (G : SimpleGraph (Fin n))

private lemma connected_of_joined {S : Finset (Fin n)} (non : S.Nonempty) (conn : Joined G S) :
    (G.induce (S : Set (Fin n))).Connected := by
  obtain ⟨x,hx⟩ := non
  let _ : Nonempty (↑(S : Set (Fin n))) := ⟨⟨x,hx⟩⟩
  refine ⟨?_⟩; intro u v
  obtain ⟨p,_,inside⟩ := conn u u.property v v.property
  exact ⟨p.induce (S : Set (Fin n)) inside⟩

private lemma joined_of_connected (s : Set (Fin n)) [DecidablePred (· ∈ s)]
    (hc : (G.induce s).Connected) : Joined G s.toFinset := by
  intro x hx y hy
  obtain ⟨p,hp⟩ := hc.exists_isPath (⟨x,by simpa using hx⟩ : s) ⟨y,by simpa using hy⟩
  let emb := Embedding.induce s (G := G)
  refine ⟨p.map emb.toHom,hp.map emb.injective,?_⟩
  have lift {u v : s} (q : (G.induce s).Walk u v) (w : Fin n)
      (hw : w ∈ (q.map emb.toHom).support) : w ∈ s.toFinset := by
    rw [Walk.support_map] at hw; obtain ⟨z,_,rfl⟩ := List.mem_map.mp hw
    exact Set.mem_toFinset.mpr z.property
  exact lift p

/-- **Every ranking is a centered proper coloring on the same labels.** Adjacent vertices
must have different ranks, and a vertex of highest rank on a connected induced set is a
center of that set.

Source: Karpas et al., [§§1–1.1, pp. 1–2](https://arxiv.org/pdf/1609.06111v1#page=2), for
the path ranking and unique-maximum viewpoint; the centered-coloring bridge is proved here. -/
theorem centered_of_ranking {k : ℕ} {c : Fin n → Fin k} (h : IsVertexRanking G c) :
    ∃ φ : G.Coloring (Fin k), (∀ x, φ x = c x) ∧ IsCentered φ := by
  classical
  have proper {x y} (e : G.Adj x y) : c x ≠ c y := by
    intro same; obtain ⟨z,hz,lt⟩ := h e.toWalk e.isPath_toWalk e.ne same
    rw [e.support_toWalk] at hz; simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
    rcases hz with rfl | rfl <;> simp_all
  let φ := Coloring.mk c proper; refine ⟨φ,fun _ => rfl,?_⟩; intro s hc
  obtain ⟨q⟩ := hc.nonempty
  have valid : RanksOn G s.toFinset (fun x => (c x).val) := by
    intro x y p path _ ne eq; exact h p path ne (Fin.ext eq)
  obtain ⟨r,m,strict⟩ := highest G valid (joined_of_connected G s hc)
    (show s.toFinset.Nonempty from ⟨q,Set.mem_toFinset.mpr q.property⟩)
  refine ⟨r,Set.mem_toFinset.mp m,?_⟩; intro w hw eq; by_contra ne
  have lt := strict w (mem_erase.mpr ⟨ne,Set.mem_toFinset.mpr hw⟩)
  exact lt.ne (congrArg Fin.val eq)

variable [DecidableRel G.Adj]

/-- **Centered colors bound the computed height.** In any subproblem the minimum
ranking height is at most the number of distinct colors that a centered coloring uses
on that set. The effectively constructed ranking may reassign those colors.

Source: derived here from the centered-coloring predicate and the deletion recurrence.
See Karpas et al., [§1.1, p. 2](https://arxiv.org/pdf/1609.06111v1#page=2), for the distinction
between a unique maximum and a uniquely occurring color. -/
theorem height_le_centered {C : Type*} [DecidableEq C] (φ : G.Coloring C) (h : IsCentered φ)
    (S : Finset (Fin n)) : (ranking G S).1 ≤ (S.image φ).card := by
  induction S using (measure Finset.card).wf.induction with
  | h S ih =>
    rcases S.eq_empty_or_nonempty with e | hs
    · subst S; have h0 := (ranking_spec G ∅).2.2 0 (fun _ => 0) (by simp)
        (by intro x y p _ ins; exact False.elim (notMem_empty _ (ins x p.start_mem_support)))
      simpa using h0
    let s := S.min' hs; let A := component G S s
    obtain ⟨has,sub,conn,closed⟩ := component_spec G S s (min'_mem _ _)
    by_cases eq : A = S
    · have joined : Joined G S := eq ▸ conn
      obtain ⟨r,mem,unique⟩ := h (S : Set _) (connected_of_joined G hs joined)
      have upper := (connected_recurrence G S hs joined).choose_spec.2.2 r mem
      have cut := ih (S.erase r) (card_lt_card (erase_ssubset mem))
      have few : (S.erase r).image φ ⊂ S.image φ := by
        apply Finset.ssubset_iff_subset_ne.mpr; refine ⟨image_subset_image (erase_subset ..),?_⟩
        intro same
        have m : φ r ∈ (S.erase r).image φ := same ▸ mem_image_of_mem _ mem
        obtain ⟨v,mv,ident⟩ := mem_image.mp m
        exact (mem_erase.mp mv).1 (unique v (mem_erase.mp mv).2 ident)
      have dec := card_lt_card few; omega
    · rw [separated_recurrence G S A sub closed]
      apply max_le
      · exact (ih A (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,eq⟩))).trans
          (card_le_card (image_subset_image sub))
      · have ss : S \ A ⊂ S := Finset.ssubset_iff_subset_ne.mpr ⟨sdiff_subset,fun e =>
          (mem_sdiff.mp (show s ∈ S \ A by rw [e]; exact min'_mem S hs)).2 has⟩
        exact (ih _ (card_lt_card ss)).trans (card_le_card (image_subset_image sdiff_subset))

/-- **The centered coloring number has the same threshold.** There exists a centered
proper coloring with $k$ available colors exactly when $k$ is at least the computed
vertex ranking height. This compares existence, not the two predicates on an unchanged
coloring.

Source: proved here using the two bridges. Karpas et al.,
[§1.1](https://arxiv.org/pdf/1609.06111v1#page=2), discuss the related coloring notions. -/
theorem centered_threshold (k : ℕ) :
    (∃ φ : G.Coloring (Fin k), IsCentered φ) ↔ (solve G).1 ≤ k := by
  constructor
  · rintro ⟨φ,h⟩; have bound := height_le_centered G φ h univ
    exact bound.trans (by simpa using card_le_univ (univ.image φ))
  · intro le; obtain ⟨c,ok⟩ := (threshold G k).mpr le
    obtain ⟨φ,_,hc⟩ := centered_of_ranking G ok; exact ⟨φ,hc⟩

end Cslib.Algorithms.Lean.ExactVertexRanking

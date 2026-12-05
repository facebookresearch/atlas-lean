/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Cayley
public import Mathlib.GroupTheory.FreeGroup.IsFreeGroup
import Mathlib.Data.List.Infix
import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# The Cayley graph of a free basis is a tree

In the canonical free group, multiplying on the right by a basis element either adds a final
letter to the reduced word or cancels its final letter. The descendants of a word are the words
with that prefix. Their only edge to the other vertices is the edge to the word with its final
letter removed. This makes every edge a bridge. The result transports along the defining
isomorphism of any free group basis.

## References

* Clara Löh, *Geometric Group Theory*, July 29, 2022, Definition 2.2.1 and Theorem 2.3.1,
  <https://loeh.app.uni-regensburg.de/teaching/ggt_ss22/lecture_notes.pdf>.
-/

@[expose] public section

namespace FreeGroupBasis

open FreeGroup SimpleGraph

private abbrev canonicalGraph (ι : Type*) : SimpleGraph (FreeGroup ι) :=
  mulCayley (Set.range (FreeGroup.of : ι → FreeGroup ι))

private theorem adj_mul_of {ι : Type*} (x : FreeGroup ι) (i : ι) :
    (canonicalGraph ι).Adj x (x * FreeGroup.of i) := by
  apply (mulCayley_adj' _ _ _).2
  refine ⟨?_, _, ⟨i, rfl⟩, Or.inl rfl⟩
  intro h
  exact FreeGroup.of_ne_one i (mul_left_cancel ((mul_one x).trans h)).symm

private theorem reachable_from_one {ι : Type*} (x : FreeGroup ι) :
    (canonicalGraph ι).Reachable 1 x := by
  refine FreeGroup.induction_on (motive := fun z ↦ (canonicalGraph ι).Reachable 1 z)
    x .rfl ?_ ?_ ?_
  · intro i
    simpa only [one_mul] using (adj_mul_of (1 : FreeGroup ι) i).reachable
  · intro i _
    simpa only [inv_mul_cancel] using (adj_mul_of (FreeGroup.of i)⁻¹ i).symm.reachable
  · intro u v hu hv
    let left : canonicalGraph ι →g canonicalGraph ι :=
      ⟨fun w ↦ u * w, fun h ↦ (mulCayley_adj_mul_iff_right).2 h⟩
    obtain ⟨walk⟩ := hv
    have translated := walk.map left
    change (canonicalGraph ι).Walk (u * 1) (u * v) at translated
    exact hu.trans ⟨by simpa only [mul_one] using translated⟩

private theorem toWord_mul_of {ι : Type*} [DecidableEq ι] (x : FreeGroup ι) (i : ι) :
    (∃ a, (x * FreeGroup.of i).toWord = x.toWord ++ [a]) ∨
      (∃ a, x.toWord = (x * FreeGroup.of i).toWord ++ [a]) := by
  rw [← FreeGroup.mk_eq_of, FreeGroup.toWord_mul_mk_eq]
  split_ifs with h
  · have hm : (i, false) ∈ x.toWord.getLast? := by simp only [Bool.not_true, h, Option.mem_some_iff]
    exact Or.inr ⟨(i, false), (List.dropLast_append_getLast? _ hm).symm⟩
  · exact Or.inl ⟨(i, true), by simp only [List.concat_eq_append]⟩

private theorem word_step_of_adj {ι : Type*} [DecidableEq ι] {x y : FreeGroup ι}
    (h : (canonicalGraph ι).Adj x y) :
    (∃ a, y.toWord = x.toWord ++ [a]) ∨ (∃ a, x.toWord = y.toWord ++ [a]) := by
  obtain ⟨_, _, ⟨i, rfl⟩, hxy | hyx⟩ := (mulCayley_adj' _ _ _).1 h
  · rw [← hxy]
    exact toWord_mul_of x i
  · rw [hyx]
    exact (toWord_mul_of y i).symm

private theorem eq_append_of_prefix {α : Type*} {w v : List α} {a : α}
    (h : w <+: v ++ [a]) (hn : ¬ w <+: v) : w = v ++ [a] := by
  have hlt : v.length < w.length :=
    lt_of_not_ge fun hle ↦ hn ((List.isPrefix_append_of_length hle).1 h)
  exact h.eq_of_length_le (by
    simpa only [List.length_append, List.length_singleton, Nat.succ_eq_add_one]
      using Nat.succ_le_of_lt hlt)

-- A walk from a word to its parent must cross the boundary of the prefix set.
private theorem bridge_of_word_append {ι : Type*} [DecidableEq ι] {u v : FreeGroup ι}
    {a : ι × Bool} (hword : v.toWord = u.toWord ++ [a]) :
    (canonicalGraph ι).IsBridge s(v, u) := by
  rw [SimpleGraph.isBridge_iff, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  rintro ⟨p, havoid⟩
  let S : Set (FreeGroup ι) := {z | v.toWord <+: z.toWord}
  have hvs : v ∈ S := ⟨[], by simp⟩
  have hus : u ∉ S := by
    intro hu
    have h := (show v.toWord <+: u.toWord from hu).length_le
    rw [hword, List.length_append, List.length_singleton] at h
    omega
  obtain ⟨d, hd, hin, hout⟩ := p.exists_boundary_dart S hvs hus
  change v.toWord <+: d.fst.toWord at hin
  change ¬ v.toWord <+: d.snd.toWord at hout
  rcases word_step_of_adj d.adj with ⟨b, hb⟩ | ⟨b, hb⟩
  · exact hout (hin.trans (hb ▸ List.prefix_append _ _))
  · have heq := eq_append_of_prefix (hb ▸ hin) hout
    have hdv : d.fst = v := FreeGroup.toWord_injective (hb.trans heq.symm)
    have hdu : d.snd = u := FreeGroup.toWord_injective
      (List.append_inj_left' (heq.symm.trans hword) (by simp only [List.length_singleton]))
    exact havoid (by simpa only [Dart.edge, hdv, hdu] using Walk.edge_mem_edges_of_mem_darts hd)

private theorem canonical_isTree (ι : Type*) : (canonicalGraph ι).IsTree := by
  classical
  refine { preconnected := fun u v ↦ (reachable_from_one u).symm.trans (reachable_from_one v)
           nonempty := ⟨1⟩
           isAcyclic := ?_ }
  rw [isAcyclic_iff_forall_adj_isBridge]
  intro u v h
  rcases word_step_of_adj h with ⟨a, ha⟩ | ⟨a, ha⟩
  · rw [Sym2.eq_swap]
    exact bridge_of_word_append ha
  · exact bridge_of_word_append ha

/-- The undirected simple Cayley graph of a group with respect to a free basis is a tree.
Adjacency uses right multiplication by a basis element or its inverse. -/
theorem isTree_mulCayley {ι G : Type*} [Group G] (b : FreeGroupBasis ι G) :
    (SimpleGraph.mulCayley (Set.range b)).IsTree := by
  let e : SimpleGraph.mulCayley (Set.range b) ≃g canonicalGraph ι :=
    { b.repr.toEquiv with
      map_rel_iff' := by
        intro u v
        change (canonicalGraph ι).Adj (b.repr u) (b.repr v) ↔
          (SimpleGraph.mulCayley (Set.range b)).Adj u v
        rw [mulCayley_adj', mulCayley_adj']
        constructor
        · rintro ⟨hne, _, ⟨i, rfl⟩, h⟩
          rw [← b.repr_apply_coe i] at h
          refine ⟨fun he ↦ hne (congrArg b.repr he), b i, ⟨i, rfl⟩, ?_⟩
          rcases h with h | h
          · exact Or.inl (b.repr.injective ((_root_.map_mul b.repr u (b i)).trans h))
          · exact Or.inr (b.repr.injective (h.trans (_root_.map_mul b.repr v (b i)).symm))
        · rintro ⟨hne, _, ⟨i, rfl⟩, h⟩
          refine ⟨fun he ↦ hne (b.repr.injective he), FreeGroup.of i, ⟨i, rfl⟩, ?_⟩
          rw [← b.repr_apply_coe i, ← _root_.map_mul, ← _root_.map_mul]
          exact h.elim (fun he ↦ Or.inl (congrArg b.repr he))
            (fun he ↦ Or.inr (congrArg b.repr he)) }
  exact e.isTree_iff.mpr (canonical_isTree ι)

end FreeGroupBasis

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.Phylogenetics.LeafDepthMetaconcept
public import MathlibExt.Combinatorics.Digraph.Caterpillar
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Caterpillars maximize convex leaf-depth metaconcepts

This module proves the rooted-tree structure of `Digraph.caterpillar` and the extremal
leaf-depth result of Fischer, Hamann and Wicke.
-/

@[expose] public section

namespace WantedExt.Biology.CaterpillarLeafDepthMetaconceptWanted

open scoped BigOperators NNReal
open WantedExt.Biology.LeafDepthMetaconceptWanted
open Digraph

universe u

private theorem cat_adj {n : ℕ} {u v : Fin (2 * n - 1)} :
    (caterpillar n).Adj u v ↔ u.val < n - 1 ∧
      ((v.val = u.val + 1 ∧ v.val < n - 1) ∨ v.val = n - 1 + u.val ∨
        (u.val = n - 2 ∧ v.val = 2 * n - 2)) :=
  Iff.rfl

private theorem cat_adj_lt {n : ℕ} {u v : Fin (2 * n - 1)}
    (h : (caterpillar n).Adj u v) : u.val < v.val := by
  rw [cat_adj] at h
  rcases h.2 with h | h | h <;> omega

private theorem cat_transGen_lt {n : ℕ} {u v : Fin (2 * n - 1)}
    (h : Relation.TransGen (caterpillar n).Adj u v) : u.val < v.val := by
  induction h with
  | single h => exact cat_adj_lt h
  | tail h₁ h₂ ih => exact ih.trans (cat_adj_lt h₂)

private theorem cat_isAcyclic (n : ℕ) : (caterpillar n).IsAcyclic := by
  intro v h
  exact (Nat.lt_irrefl v.val) (cat_transGen_lt h)

private theorem cat_not_adj_zero {n : ℕ} (hn : 1 ≤ n) (u : Fin (2 * n - 1)) :
    ¬ (caterpillar n).Adj u (caterpillarRoot n hn) := by
  intro h
  rw [cat_adj] at h
  simp only [caterpillarRoot] at h
  omega

private theorem cat_existsUnique_parent {n : ℕ} (hn : 2 ≤ n) (w : Fin (2 * n - 1))
    (hw : w ≠ caterpillarRoot n (by omega)) : ∃! u, (caterpillar n).Adj u w := by
  have hw0 : w.val ≠ 0 := fun h => hw (Fin.ext h)
  have hwl := w.isLt
  let uval := if w.val < n - 1 then w.val - 1
    else if w.val = 2 * n - 2 then n - 2 else w.val - (n - 1)
  have huval : uval < 2 * n - 1 := by
    dsimp [uval]
    split_ifs <;> omega
  refine ⟨⟨uval, huval⟩, ?_, ?_⟩
  · change (caterpillar n).Adj ⟨uval, huval⟩ w
    rw [cat_adj]
    dsimp [uval]
    split_ifs <;> omega
  · intro y hy
    rw [cat_adj] at hy
    apply Fin.ext
    dsimp [uval]
    rcases hy.2 with h | h | h <;> split_ifs <;> omega

private theorem cat_spine_reach {n : ℕ} (hn : 2 ≤ n) :
    ∀ k (hk : k < n - 1),
      Relation.ReflTransGen (caterpillar n).Adj (caterpillarRoot n (by omega))
        ⟨k, by omega⟩ := by
  intro k
  induction k with
  | zero =>
      intro hk
      exact Relation.ReflTransGen.refl
  | succ k ih =>
      intro hk
      have hk' : k < n - 1 := by omega
      have hadj : (caterpillar n).Adj
          (⟨k, by omega⟩ : Fin (2 * n - 1)) ⟨k + 1, by omega⟩ := by
        change k < n - 1 ∧
          ((k + 1 = k + 1 ∧ k + 1 < n - 1) ∨ k + 1 = n - 1 + k ∨
            (k = n - 2 ∧ k + 1 = 2 * n - 2))
        omega
      exact (ih hk').tail hadj

private theorem cat_reach (n : ℕ) (hn : 2 ≤ n) (v : Fin (2 * n - 1)) :
    Relation.ReflTransGen (caterpillar n).Adj (caterpillarRoot n (by omega)) v := by
  by_cases hv : v.val < n - 1
  · simpa only using cat_spine_reach hn v.val hv
  by_cases hlast : v.val = 2 * n - 2
  · let u : Fin (2 * n - 1) := ⟨n - 2, by omega⟩
    have hu := cat_spine_reach hn (n - 2) (by omega)
    exact hu.tail (by rw [cat_adj]; dsimp [u]; omega)
  · let u : Fin (2 * n - 1) := ⟨v.val - (n - 1), by omega⟩
    have huval : u.val < n - 1 := by dsimp [u]; omega
    have hu := cat_spine_reach hn u.val huval
    exact hu.tail (by rw [cat_adj]; dsimp [u]; omega)

private theorem exists_path_list_of_reflTransGen {α : Type*} {R : α → α → Prop} {a b : α}
    (h : Relation.ReflTransGen R a b) :
    ∃ p : List α, p.IsChain R ∧ p.head? = some a ∧ p.getLast? = some b := by
  induction h with
  | refl => exact ⟨[a], by simp, by simp, by simp⟩
  | @tail b c hab hbc ih =>
      obtain ⟨p, hp, hhead, hlast⟩ := ih
      refine ⟨p ++ [c], hp.append (by simp) ?_, ?_, ?_⟩
      · intro x hx y hy
        have hyc : y = c := by simpa using hy.symm
        subst y
        have hx' : x = b := by simpa [hlast] using hx.symm
        simpa [hx'] using hbc
      · simp [hhead]
      · simp

private theorem chain_length_add_rank {α : Type*} {R : α → α → Prop}
    (rank : α → ℕ) (hstep : ∀ {a b}, R a b → rank b = rank a + 1) :
    ∀ (p : List α) (a b : α), p.IsChain R → p.head? = some a →
      p.getLast? = some b → p.length + rank a = rank b + 1 := by
  intro p
  induction p with
  | nil =>
      intro a b hp hhead hlast
      simp at hhead
  | cons x xs ih =>
      intro a b hp hhead hlast
      cases xs with
      | nil =>
          simp only [List.head?_cons, Option.some.injEq] at hhead
          simp only [List.getLast?_singleton, Option.some.injEq] at hlast
          subst a
          subst b
          simp only [List.length_singleton]
          omega
      | cons y ys =>
          have hparts := (List.isChain_cons.mp hp)
          have hxy : R x y := hparts.1 y (by simp)
          have htail : (y :: ys).IsChain R := hparts.2
          have hhead' : (y :: ys).head? = some y := by simp
          have hlast' : (y :: ys).getLast? = some b := by simpa using hlast
          have hih := ih y b htail hhead' hlast'
          simp only [List.head?_cons, Option.some.injEq] at hhead
          subst a
          have hxy' := hstep hxy
          simp only [List.length_cons] at hih ⊢
          omega

private noncomputable def rootedParent {V : Type*} {G : Digraph V} {r v : V}
    (hG : G.IsRootedTree r) (hv : v ≠ r) : V :=
  Classical.choose (hG.2.2.1 v hv)

private theorem rootedParent_adj {V : Type*} {G : Digraph V} {r v : V}
    (hG : G.IsRootedTree r) (hv : v ≠ r) : G.Adj (rootedParent hG hv) v :=
  (Classical.choose_spec (hG.2.2.1 v hv)).1

private theorem rootedParent_eq {V : Type*} {G : Digraph V} {r v u : V}
    (hG : G.IsRootedTree r) (hv : v ≠ r) (h : G.Adj u v) : rootedParent hG hv = u :=
  ((Classical.choose_spec (hG.2.2.1 v hv)).2 u h).symm

private noncomputable def rootedRank {V : Type*} [Finite V] (G : Digraph V) (r : V)
    (hG : G.IsRootedTree r) : V → ℕ :=
  letI := Classical.decEq V
  (Digraph.isAcyclic_iff_wellFounded.mp hG.1).fix fun v rec =>
    if hv : v = r then 0 else rec (rootedParent hG hv) (rootedParent_adj hG hv) + 1

private theorem rootedRank_root {V : Type*} [Finite V] {G : Digraph V} {r : V}
    (hG : G.IsRootedTree r) : rootedRank G r hG r = 0 := by
  rw [rootedRank, WellFounded.fix_eq]
  simp

private theorem rootedRank_adj {V : Type*} [Finite V] {G : Digraph V} {r u v : V}
    (hG : G.IsRootedTree r) (h : G.Adj u v) :
    rootedRank G r hG v = rootedRank G r hG u + 1 := by
  have hv : v ≠ r := fun hvr => hG.2.1 u (hvr ▸ h)
  rw [rootedRank, WellFounded.fix_eq]
  simp only [dite_eq_right hv]
  rw [rootedParent_eq hG hv h]

private theorem rootedRank_pos_of_ne {V : Type*} [Finite V] {G : Digraph V} {r x : V}
    (hG : G.IsRootedTree r) (hx : x ≠ r) : 0 < rootedRank G r hG x := by
  obtain ⟨p, hp, -⟩ := hG.2.2.1 x hx
  rw [rootedRank_adj hG hp]
  omega

private theorem leafDepth_eq_rootedRank {V : Type*} [Finite V] {G : Digraph V}
    {r : V} (hG : G.IsRootedTree r) (v : V) :
    leafDepth G r v = rootedRank G r hG v := by
  unfold leafDepth
  have hset :
      {d | ∃ p : List V, p ∈ G.paths ∧ p.head? = some r ∧ p.getLast? = some v ∧
        p.length = d + 1} = {rootedRank G r hG v} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, hhead, hlast, hlen⟩
      have hrank := chain_length_add_rank (rootedRank G r hG) (rootedRank_adj hG) p r v
        hp.1 hhead hlast
      rw [rootedRank_root hG, hlen] at hrank
      omega
    · intro hd
      subst d
      obtain ⟨p, hp, hhead, hlast⟩ := exists_path_list_of_reflTransGen (hG.2.2.2 v)
      have hlen := chain_length_add_rank (rootedRank G r hG) (rootedRank_adj hG) p r v
        hp hhead hlast
      rw [rootedRank_root hG] at hlen
      refine ⟨p, ⟨hp, hG.1.nodup_of_isChain hp⟩, hhead, hlast, ?_⟩
      omega
  rw [hset]
  simp

private theorem isChain_map {α β : Type*} {R : α → α → Prop} {S : β → β → Prop}
    (e : α → β) (hmap : ∀ {a b}, R a b → S (e a) (e b)) {p : List α}
    (hp : p.IsChain R) : (p.map e).IsChain S := by
  induction hp with
  | nil => exact .nil
  | singleton a => exact .singleton (e a)
  | cons_cons hab _ ih => exact .cons_cons (hmap hab) ih

private theorem rootedRank_equiv {V W : Type*} [Finite V] [Finite W]
    {G : Digraph V} {H : Digraph W} {r : V} {s : W}
    (hG : G.IsRootedTree r) (hH : H.IsRootedTree s) (e : V ≃ W)
    (hroot : e r = s) (hAdj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (x : V) :
    rootedRank G r hG x = rootedRank H s hH (e x) := by
  obtain ⟨p, hp, hhead, hlast⟩ := exists_path_list_of_reflTransGen (hG.2.2.2 x)
  have hpH : (p.map e).IsChain H.Adj := isChain_map e (fun h => (hAdj _ _).mp h) hp
  have hheadH : (p.map e).head? = some s := by
    rw [List.head?_map, hhead, Option.map_some, hroot]
  have hlastH : (p.map e).getLast? = some (e x) := by
    rw [List.getLast?_map, hlast, Option.map_some]
  have hlenG := chain_length_add_rank (rootedRank G r hG) (rootedRank_adj hG)
    p r x hp hhead hlast
  have hlenH := chain_length_add_rank (rootedRank H s hH) (rootedRank_adj hH)
    (p.map e) s (e x) hpH hheadH hlastH
  rw [rootedRank_root hG] at hlenG
  rw [rootedRank_root hH, List.length_map] at hlenH
  omega

private theorem leafDepth_equiv {V W : Type*} [Finite V] [Finite W]
    {G : Digraph V} {H : Digraph W}
    {r : V} {s : W} (hG : G.IsRootedTree r) (hH : H.IsRootedTree s) (e : V ≃ W)
    (hroot : e r = s) (hAdj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (x : V) :
    leafDepth G r x = leafDepth H s (e x) := by
  rw [leafDepth_eq_rootedRank hG, leafDepth_eq_rootedRank hH]
  exact rootedRank_equiv hG hH e hroot hAdj x

private theorem mem_leaves_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {H : Digraph W} [DecidableRel H.Adj]
    (e : V ≃ W) (hAdj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v)) (x : V) :
    x ∈ G.leaves ↔ e x ∈ H.leaves := by
  rw [Digraph.mem_leaves, Digraph.mem_leaves]
  constructor
  · intro hx y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    exact hx z ((hAdj x z).mpr hy)
  · intro hx z hz
    exact hx (e z) ((hAdj x z).mp hz)

private theorem leafDepthMetaconcept_equiv {V W : Type*} [Fintype V] [Fintype W]
    {G : Digraph V} [DecidableRel G.Adj] {H : Digraph W} [DecidableRel H.Adj]
    {r : V} {s : W} (hG : G.IsRootedTree r) (hH : H.IsRootedTree s) (e : V ≃ W)
    (hroot : e r = s) (hAdj : ∀ u v, G.Adj u v ↔ H.Adj (e u) (e v))
    (f : ℝ≥0 → ℝ) : leafDepthMetaconcept G r f = leafDepthMetaconcept H s f := by
  classical
  unfold leafDepthMetaconcept
  apply Finset.sum_bij (fun x _ => e x)
  · intro x hx
    exact (mem_leaves_equiv e hAdj x).mp hx
  · intro x hx y hy hxy
    exact e.injective hxy
  · intro y hy
    refine ⟨e.symm y, (mem_leaves_equiv e hAdj (e.symm y)).mpr ?_, e.apply_symm_apply y⟩
    simpa using hy
  · intro x hx
    rw [leafDepth_equiv hG hH e hroot hAdj x]

private def children {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Finset V :=
  Finset.univ.filter (G.Adj v)

private noncomputable def internalVertices {V : Type*} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] : Finset V := by
  classical
  exact Finset.univ \ G.leaves

private theorem mem_internalVertices {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {v : V} : v ∈ internalVertices G ↔ v ∉ G.leaves := by
  classical
  rw [internalVertices, Finset.mem_sdiff]
  simp

private theorem sum_card_children_eq {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r) :
    ∑ v : V, (children G v).card = Fintype.card V - 1 := by
  classical
  calc
    ∑ v : V, (children G v).card =
        ∑ v : V, ∑ w : V, if G.Adj v w then 1 else 0 := by simp [children]
    _ = ∑ w : V, ∑ v : V, if G.Adj v w then 1 else 0 := Finset.sum_comm
    _ = ∑ w : V, if w = r then 0 else 1 := by
      apply Finset.sum_congr rfl
      intro w _
      by_cases hw : w = r
      · subst w
        simp only [ite_true]
        apply Finset.sum_eq_zero
        intro v _
        simp [hG.2.1 v]
      · obtain ⟨p, hp, huniq⟩ := hG.2.2.1 w hw
        rw [ite_eq_right hw]
        rw [Finset.sum_eq_single p]
        · simp [hp]
        · intro q _ hqp
          simp only [ite_eq_right_iff]
          intro hq
          exfalso
          exact hqp (huniq q hq)
        · intro hpnot
          exact (hpnot (Finset.mem_univ p)).elim
    _ = Fintype.card V - 1 := by
      calc
        (∑ w : V, if w = r then 0 else 1) =
            (Finset.univ.filter fun w : V => w ≠ r).card := by
          rw [Finset.card_filter]
          apply Finset.sum_congr rfl
          intro w _
          by_cases hw : w = r <;> simp [hw]
        _ = (Finset.univ.erase r).card := by
          congr 1
          ext w
          simp [eq_comm]
        _ = Fintype.card V - 1 := by
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ]

private theorem two_le_card_children_of_internal {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj]
    (hbranch : ∀ v, (children G v).card ≠ 1) {v : V} (hv : v ∈ internalVertices G) :
    2 ≤ (children G v).card := by
  classical
  have hvleaf : v ∉ G.leaves := by
    rw [internalVertices, Finset.mem_sdiff] at hv
    exact hv.2
  rw [Digraph.mem_leaves] at hvleaf
  push Not at hvleaf
  obtain ⟨w, hw⟩ := hvleaf
  have hpos : 0 < (children G v).card := Finset.card_pos.mpr ⟨w, by simp [children, hw]⟩
  have hone := hbranch v
  omega

private theorem card_internal_le_leaves_sub_one {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) :
    (internalVertices G).card ≤ G.leaves.card - 1 := by
  classical
  have hsum : 2 * (internalVertices G).card ≤ ∑ v : V, (children G v).card := by
    calc
      2 * (internalVertices G).card = ∑ v ∈ internalVertices G, 2 := by
        simp [Nat.mul_comm]
      _ ≤ ∑ v ∈ internalVertices G, (children G v).card := by
        exact Finset.sum_le_sum fun v hv => two_le_card_children_of_internal hbranch hv
      _ ≤ ∑ v : V, (children G v).card := by
        exact Finset.sum_le_sum_of_subset (Finset.subset_univ _)
  rw [sum_card_children_eq hG] at hsum
  have hpartition : (internalVertices G).card + G.leaves.card = Fintype.card V := by
    rw [internalVertices, Finset.card_sdiff]
    simp only [Finset.inter_univ, Finset.card_univ]
    have := Finset.card_le_univ G.leaves
    omega
  omega

private theorem root_mem_leaves_of_one_leaf {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) (hleaves : G.leaves.card = 1) :
    r ∈ G.leaves := by
  classical
  have hint : (internalVertices G).card = 0 := by
    have hle := card_internal_le_leaves_sub_one hG hbranch
    rw [hleaves] at hle
    omega
  by_contra hr
  have hrint : r ∈ internalVertices G := by
    rw [internalVertices, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ r, hr⟩
  have := Finset.card_pos.mpr ⟨r, hrint⟩
  omega

private theorem eq_root_of_root_leaf {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r x : V}
    (hG : G.IsRootedTree r) (hrleaf : r ∈ G.leaves) : x = r := by
  have hreach := hG.2.2.2 x
  induction hreach with
  | refl => rfl
  | @tail u v _ huv ih =>
      exfalso
      exact (Digraph.mem_leaves.mp hrleaf v) (ih ▸ huv)

private theorem rootedTree_singleton_iso {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) (hleaves : G.leaves.card = 1) :
    ∃ e : V ≃ Fin 1, e r = caterpillarRoot 1 (by omega) ∧
      ∀ u v, G.Adj u v ↔ (caterpillar 1).Adj (e u) (e v) := by
  classical
  have hrleaf := root_mem_leaves_of_one_leaf hG hbranch hleaves
  let e : V ≃ Fin 1 :=
    { toFun := fun _ => ⟨0, by omega⟩
      invFun := fun _ => r
      left_inv := fun x => (eq_root_of_root_leaf hG hrleaf).symm
      right_inv := fun y => Fin.ext (by omega) }
  refine ⟨e, ?_, ?_⟩
  · apply Fin.ext
    rfl
  · intro u v
    constructor
    · intro huv
      exfalso
      have hu : u = r := eq_root_of_root_leaf hG hrleaf
      exact (Digraph.mem_leaves.mp hrleaf v) (hu ▸ huv)
    · intro huv
      rw [cat_adj] at huv
      omega

private theorem leafDepthMetaconcept_one_leaf {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) (hleaves : G.leaves.card = 1)
    (f : ℝ≥0 → ℝ) : leafDepthMetaconcept G r f = f 0 := by
  classical
  have hint : (internalVertices G).card = 0 := by
    have hle := card_internal_le_leaves_sub_one hG hbranch
    rw [hleaves] at hle
    omega
  have hrleaf : r ∈ G.leaves := by
    by_contra hr
    have hrint : r ∈ internalVertices G := by
      rw [internalVertices, Finset.mem_sdiff]
      exact ⟨Finset.mem_univ r, hr⟩
    have := Finset.card_pos.mpr ⟨r, hrint⟩
    omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hleaves
  rw [ha] at hrleaf
  have har : a = r := by
    have hra : r = a := by simpa only [Finset.mem_singleton] using hrleaf
    exact hra.symm
  subst a
  unfold leafDepthMetaconcept
  rw [ha]
  simp [leafDepth_eq_rootedRank hG, rootedRank_root hG]

private theorem exists_adj_of_mem_dropLast {α : Type*} {R : α → α → Prop} :
    ∀ {p : List α}, p.IsChain R → ∀ {x}, x ∈ p.dropLast → ∃ y, R x y := by
  intro p hp x hx
  induction p with
  | nil => simp at hx
  | cons a l ih =>
      cases l with
      | nil => simp at hx
      | cons b l =>
          have hparts := List.isChain_cons.mp hp
          simp only [List.dropLast_cons_cons, List.mem_cons] at hx
          rcases hx with rfl | hx
          · exact ⟨b, hparts.1 b (by simp)⟩
          · exact ih hparts.2 hx

private theorem leafDepth_le_card_internal {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r x : V} (hG : G.IsRootedTree r) (_hx : x ∈ G.leaves) :
    leafDepth G r x ≤ (internalVertices G).card := by
  classical
  obtain ⟨p, hp, hhead, hlast⟩ := exists_path_list_of_reflTransGen (hG.2.2.2 x)
  have hlen := chain_length_add_rank (rootedRank G r hG) (rootedRank_adj hG) p r x
    hp hhead hlast
  rw [rootedRank_root hG] at hlen
  have hdepth := leafDepth_eq_rootedRank hG x
  rw [hdepth]
  have hnodup : p.dropLast.Nodup :=
    List.Nodup.sublist (List.dropLast_sublist p) (hG.1.nodup_of_isChain hp)
  have hsub : p.dropLast.toFinset ⊆ internalVertices G := by
    intro v hv
    rw [List.mem_toFinset] at hv
    rw [internalVertices, Finset.mem_sdiff]
    refine ⟨Finset.mem_univ v, ?_⟩
    rw [Digraph.mem_leaves]
    obtain ⟨w, hvw⟩ := exists_adj_of_mem_dropLast hp hv
    exact fun h => h w hvw
  have hcard := Finset.card_le_card hsub
  rw [List.toFinset_card_of_nodup hnodup, List.length_dropLast] at hcard
  have hpne : p ≠ [] := by intro h; subst h; simp at hhead
  have hplen : 0 < p.length := List.length_pos_iff.mpr hpne
  omega

private theorem root_mem_internal_of_two_leaves {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r) {n : ℕ}
    (hleaves : G.leaves.card = n) (hn : 2 ≤ n) : r ∈ internalVertices G := by
  classical
  rw [internalVertices, Finset.mem_sdiff]
  refine ⟨Finset.mem_univ r, ?_⟩
  intro hr
  have hr' := (Digraph.mem_leaves.mp hr)
  have hall : ∀ v : V, v = r := by
    intro v
    induction hG.2.2.2 v with
    | refl => rfl
    | @tail u v _ huv ih =>
        exfalso
        exact hr' v (ih ▸ huv)
  have hcard : Fintype.card V = 1 := Fintype.card_eq_one_iff.mpr ⟨r, hall⟩
  have hle := Finset.card_le_univ G.leaves
  rw [hleaves, hcard] at hle
  omega

private theorem exists_deepest_internal {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) {n : ℕ}
    (hleaves : G.leaves.card = n) (hn : 2 ≤ n) :
    ∃ v ∈ internalVertices G,
      (∀ w ∈ internalVertices G, rootedRank G r hG w ≤ rootedRank G r hG v) ∧
      2 ≤ (children G v).card ∧ children G v ⊆ G.leaves := by
  classical
  have hnonempty : (internalVertices G).Nonempty :=
    ⟨r, root_mem_internal_of_two_leaves hG hleaves hn⟩
  obtain ⟨v, hv, hmax⟩ := Finset.exists_max_image (internalVertices G)
    (rootedRank G r hG) hnonempty
  refine ⟨v, hv, hmax, two_le_card_children_of_internal hbranch hv, ?_⟩
  intro w hw
  have hvw : G.Adj v w := by simpa [children] using hw
  rw [Digraph.mem_leaves]
  intro z hwz
  have hwint : w ∈ internalVertices G := by
    rw [internalVertices, Finset.mem_sdiff]
    exact ⟨Finset.mem_univ w, fun hleaf => (Digraph.mem_leaves.mp hleaf) z hwz⟩
  have hle := hmax w hwint
  have hstep := rootedRank_adj hG hvw
  omega

private abbrev PrunedVertex {V : Type u} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (v : V) : Type u :=
  {x : V // x ∉ children G v}

private noncomputable instance prunedVertexFintype {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (v : V) : Fintype (PrunedVertex G v) := by
  classical
  unfold PrunedVertex
  infer_instance

private abbrev prunedGraph {V : Type*} [Fintype V] (G : Digraph V) [DecidableRel G.Adj]
    (v : V) : Digraph (PrunedVertex G v) where
  Adj x y := G.Adj x.1 y.1

private instance prunedGraphDecidableRel {V : Type u} [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] (v : V) : DecidableRel (prunedGraph G v).Adj := by
  intro x y
  exact inferInstanceAs (Decidable (G.Adj x.1 y.1))

private theorem root_not_mem_children {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r v : V} (hG : G.IsRootedTree r) : r ∉ children G v := by
  intro h
  exact hG.2.1 v (by simpa [children] using h)

private theorem self_not_mem_children {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r v : V} (hG : G.IsRootedTree r) : v ∉ children G v := by
  intro h
  exact hG.1.irrefl v (by simpa [children] using h)

private theorem parent_not_mem_children_of_children_leaves {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {c p x : V}
    (hchildren : children G c ⊆ G.leaves) (hpx : G.Adj p x) : p ∉ children G c := by
  intro hp
  exact (Digraph.mem_leaves.mp (hchildren hp)) x hpx

private theorem pruned_isRootedTree {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) :
    (prunedGraph G c).IsRootedTree
      (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) := by
  classical
  apply Digraph.isRootedTree_iff.mpr
  refine ⟨?_, ?_, ?_⟩
  · intro u hu
    exact hG.2.1 u.1 hu
  · intro x hx
    have hxv : x.1 ≠ r := by
      intro h
      apply hx
      apply Subtype.ext
      exact h
    obtain ⟨p, hp, huniq⟩ := hG.2.2.1 x.1 hxv
    have hpmem := parent_not_mem_children_of_children_leaves hchildren hp
    refine ⟨⟨p, hpmem⟩, hp, ?_⟩
    intro q hq
    apply Subtype.ext
    exact huniq q.1 hq
  · intro x
    let wf : WellFounded G.Adj := Digraph.isAcyclic_iff_wellFounded.mp hG.1
    refine wf.induction x.1 (C := fun y => ∀ hy : y ∉ children G c,
      Relation.ReflTransGen (prunedGraph G c).Adj
        (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) ⟨y, hy⟩) ?_ x.2
    intro y ih hy
    by_cases hyr : y = r
    · subst y
      exact Relation.ReflTransGen.refl
    · obtain ⟨p, hp, -⟩ := hG.2.2.1 y hyr
      have hpmem := parent_not_mem_children_of_children_leaves hchildren hp
      exact (ih p hp hpmem).tail hp

private theorem pruned_child_survives {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c u x : V} (hG : G.IsRootedTree r) (huc : u ≠ c)
    (hux : G.Adj u x) : x ∉ children G c := by
  intro hcx
  have hcx' : G.Adj c x := by simpa [children] using hcx
  have hxr : x ≠ r := fun h => hG.2.1 u (h ▸ hux)
  obtain ⟨p, -, huniq⟩ := hG.2.2.1 x hxr
  exact huc ((huniq u hux).trans (huniq c hcx').symm)

private theorem pruned_children_card_of_ne {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (u : PrunedVertex G c) (huc : u.1 ≠ c) :
    (children (prunedGraph G c) u).card = (children G u.1).card := by
  classical
  apply Finset.card_bij (fun x _ => x.1)
  · intro x hx
    simpa [children, prunedGraph] using hx
  · intro x _ y _ hxy
    exact Subtype.ext hxy
  · intro x hx
    have hux : G.Adj u.1 x := by simpa [children] using hx
    have hxmem := pruned_child_survives hG huc hux
    refine ⟨⟨x, hxmem⟩, ?_, rfl⟩
    rw [children, Finset.mem_filter]
    exact ⟨Finset.mem_univ _, hux⟩

private theorem pruned_center_is_leaf {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r) :
    (⟨c, self_not_mem_children hG⟩ : PrunedVertex G c) ∈ (prunedGraph G c).leaves := by
  rw [Digraph.mem_leaves]
  intro x hcx
  exact x.2 (by simpa [children, prunedGraph] using hcx)

private theorem pruned_mem_leaves_iff {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (x : PrunedVertex G c) :
    x ∈ (prunedGraph G c).leaves ↔ x.1 = c ∨ x.1 ∈ G.leaves := by
  constructor
  · intro hx
    by_cases hxc : x.1 = c
    · exact Or.inl hxc
    · right
      rw [Digraph.mem_leaves]
      intro y hxy
      have hymem := pruned_child_survives hG hxc hxy
      exact (Digraph.mem_leaves.mp hx) ⟨y, hymem⟩ hxy
  · rintro (hxc | hx)
    · have hxeq : x = (⟨c, self_not_mem_children hG⟩ : PrunedVertex G c) :=
        Subtype.ext hxc
      rw [hxeq]
      exact pruned_center_is_leaf hG
    · rw [Digraph.mem_leaves]
      intro y hxy
      exact (Digraph.mem_leaves.mp hx) y.1 hxy

private theorem pruned_no_unary {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (hbranch : ∀ v, (children G v).card ≠ 1) :
    ∀ u, (children (prunedGraph G c) u).card ≠ 1 := by
  intro u
  by_cases huc : u.1 = c
  · have hleaf : u ∈ (prunedGraph G c).leaves :=
      (pruned_mem_leaves_iff hG u).mpr (Or.inl huc)
    rw [Digraph.mem_leaves] at hleaf
    have hzero : children (prunedGraph G c) u = ∅ := by
      ext x
      simp only [Finset.notMem_empty, iff_false]
      intro hx
      exact hleaf x (by simpa [children] using hx)
    rw [hzero]
    simp
  · rw [pruned_children_card_of_ne hG u huc]
    exact hbranch u.1

private theorem pruned_leaves_card {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r) (hc : c ∉ G.leaves)
    (hchildren : children G c ⊆ G.leaves) :
    (prunedGraph G c).leaves.card = G.leaves.card - (children G c).card + 1 := by
  classical
  have hcard : (prunedGraph G c).leaves.card =
      (insert c (G.leaves \ children G c)).card := by
    apply Finset.card_bij (fun x _ => x.1)
    · intro x hx
      rcases (pruned_mem_leaves_iff hG x).mp hx with hxc | hxleaf
      · simp [hxc]
      · simp only [Finset.mem_insert, Finset.mem_sdiff]
        exact Or.inr ⟨hxleaf, x.2⟩
    · intro x _ y _ hxy
      exact Subtype.ext hxy
    · intro y hy
      simp only [Finset.mem_insert, Finset.mem_sdiff] at hy
      rcases hy with hyc | ⟨hyleaf, hychild⟩
      · have hymem : y ∉ children G c := by
          simpa [hyc] using (self_not_mem_children hG : c ∉ children G c)
        let x : PrunedVertex G c := ⟨y, hymem⟩
        refine ⟨x, (pruned_mem_leaves_iff hG x).mpr (Or.inl hyc), rfl⟩
      · let x : PrunedVertex G c := ⟨y, hychild⟩
        refine ⟨x, (pruned_mem_leaves_iff hG x).mpr (Or.inr hyleaf), rfl⟩
  rw [hcard, Finset.card_insert_of_notMem]
  · rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hchildren]
  · simp [hc]

private theorem pruned_rootedRank {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) (x : PrunedVertex G c) :
    rootedRank (prunedGraph G c) (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c)
        (pruned_isRootedTree hG hchildren) x = rootedRank G r hG x.1 := by
  classical
  let wf : WellFounded G.Adj := Digraph.isAcyclic_iff_wellFounded.mp hG.1
  refine wf.induction x.1 (C := fun y => ∀ hy : y ∉ children G c,
    rootedRank (prunedGraph G c) (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c)
        (pruned_isRootedTree hG hchildren) ⟨y, hy⟩ = rootedRank G r hG y) ?_ x.2
  intro y ih hy
  by_cases hyr : y = r
  · subst y
    rw [rootedRank_root, rootedRank_root]
  · obtain ⟨p, hp, -⟩ := hG.2.2.1 y hyr
    have hpmem := parent_not_mem_children_of_children_leaves hchildren hp
    have hpP : (prunedGraph G c).Adj (⟨p, hpmem⟩ : PrunedVertex G c) ⟨y, hy⟩ := hp
    rw [rootedRank_adj (pruned_isRootedTree hG hchildren) hpP, rootedRank_adj hG hp,
      ih p hp hpmem]

private theorem pruned_leafDepth {V : Type*} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) (x : PrunedVertex G c) :
    leafDepth (prunedGraph G c) (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) x =
      leafDepth G r x.1 := by
  rw [leafDepth_eq_rootedRank (pruned_isRootedTree hG hchildren),
    leafDepth_eq_rootedRank hG, pruned_rootedRank hG hchildren]

private theorem pruned_leafDepthMetaconcept_balance {V : Type*} [Fintype V]
    {G : Digraph V} [DecidableRel G.Adj] {r c : V} (hG : G.IsRootedTree r)
    (hc : c ∉ G.leaves) (hchildren : children G c ⊆ G.leaves) (f : ℝ≥0 → ℝ) :
    leafDepthMetaconcept G r f + f (leafDepth G r c : ℝ≥0) =
      leafDepthMetaconcept (prunedGraph G c)
          (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) f +
        (children G c).card • f ((leafDepth G r c + 1 : ℕ) : ℝ≥0) := by
  classical
  let S : Finset V := G.leaves \ children G c
  have hpruned : leafDepthMetaconcept (prunedGraph G c)
      (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) f =
      f (leafDepth G r c : ℝ≥0) + ∑ x ∈ S, f (leafDepth G r x : ℝ≥0) := by
    unfold leafDepthMetaconcept
    calc
      (∑ x ∈ (prunedGraph G c).leaves,
          f (leafDepth (prunedGraph G c)
            (⟨r, root_not_mem_children hG⟩ : PrunedVertex G c) x : ℝ≥0)) =
          ∑ y ∈ insert c S, f (leafDepth G r y : ℝ≥0) := by
        apply Finset.sum_bij (fun x _ => x.1)
        · intro x hx
          dsimp [S]
          simp only [Finset.mem_insert, Finset.mem_sdiff]
          rcases (pruned_mem_leaves_iff hG x).mp hx with hxc | hxleaf
          · exact Or.inl hxc
          · exact Or.inr ⟨hxleaf, x.2⟩
        · intro x _ y _ hxy
          exact Subtype.ext hxy
        · intro y hy
          dsimp [S] at hy
          simp only [Finset.mem_insert, Finset.mem_sdiff] at hy
          rcases hy with hyc | ⟨hyleaf, hychild⟩
          · have hymem : y ∉ children G c := by
              simpa [hyc] using (self_not_mem_children hG : c ∉ children G c)
            let x : PrunedVertex G c := ⟨y, hymem⟩
            refine ⟨x, (pruned_mem_leaves_iff hG x).mpr (Or.inl hyc), rfl⟩
          · let x : PrunedVertex G c := ⟨y, hychild⟩
            refine ⟨x, (pruned_mem_leaves_iff hG x).mpr (Or.inr hyleaf), rfl⟩
        · intro x hx
          rw [pruned_leafDepth hG hchildren]
      _ = f (leafDepth G r c : ℝ≥0) + ∑ x ∈ S,
          f (leafDepth G r x : ℝ≥0) := by
        rw [Finset.sum_insert]
        simp [S, hc]
  have horiginal : leafDepthMetaconcept G r f =
      (∑ x ∈ S, f (leafDepth G r x : ℝ≥0)) +
        (children G c).card • f ((leafDepth G r c + 1 : ℕ) : ℝ≥0) := by
    unfold leafDepthMetaconcept
    rw [← Finset.sum_sdiff hchildren]
    congr 1
    rw [← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro x hx
    have hcx : G.Adj c x := by simpa [children] using hx
    rw [leafDepth_eq_rootedRank hG, leafDepth_eq_rootedRank hG,
      rootedRank_adj hG hcx]
  rw [horiginal, hpruned]
  ring

private noncomputable def catRank (n : ℕ) (v : Fin (2 * n - 1)) : ℕ :=
  if v.val < n - 1 then v.val else if v.val = 2 * n - 2 then n - 1 else v.val - (n - 2)

private theorem catRank_root (n : ℕ) (hn : 1 ≤ n) :
    catRank n (caterpillarRoot n hn) = 0 := by
  unfold catRank caterpillarRoot
  change (if 0 < n - 1 then 0 else if 0 = 2 * n - 2 then n - 1 else 0 - (n - 2)) = 0
  split_ifs <;> omega

private theorem catRank_adj {n : ℕ} (hn : 2 ≤ n) {u v : Fin (2 * n - 1)}
    (h : (caterpillar n).Adj u v) : catRank n v = catRank n u + 1 := by
  rw [cat_adj] at h
  unfold catRank
  rcases h.2 with h | h | h
  · split_ifs <;> omega
  · split_ifs <;> omega
  · split_ifs <;> omega

private theorem cat_leafDepth {n : ℕ} (hn : 2 ≤ n) (v : Fin (2 * n - 1)) :
    leafDepth (caterpillar n) (caterpillarRoot n (by omega)) v = catRank n v := by
  unfold leafDepth
  have hset :
      {d | ∃ p : List (Fin (2 * n - 1)), p ∈ (caterpillar n).paths ∧
        p.head? = some (caterpillarRoot n (by omega)) ∧ p.getLast? = some v ∧
          p.length = d + 1} = {catRank n v} := by
    ext d
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨p, hp, hhead, hlast, hlen⟩
      have hrank := chain_length_add_rank (catRank n) (catRank_adj hn) p
        (caterpillarRoot n (by omega)) v hp.1 hhead hlast
      rw [catRank_root n (by omega), hlen] at hrank
      omega
    · intro hd
      subst d
      obtain ⟨p, hp, hhead, hlast⟩ := exists_path_list_of_reflTransGen (cat_reach n hn v)
      have hlen := chain_length_add_rank (catRank n) (catRank_adj hn) p
        (caterpillarRoot n (by omega)) v hp hhead hlast
      rw [catRank_root n (by omega)] at hlen
      refine ⟨p, ⟨hp, cat_isAcyclic n |>.nodup_of_isChain hp⟩, hhead, hlast, ?_⟩
      omega
  rw [hset]
  simp

private theorem cat_isRootedTree (n : ℕ) (hn : 1 ≤ n) :
    (caterpillar n).IsRootedTree (caterpillarRoot n hn) := by
  rcases hn.eq_or_lt with rfl | hn
  · apply Digraph.isRootedTree_iff.mpr
    refine ⟨cat_not_adj_zero (n := 1) (by omega), ?_, ?_⟩
    · intro v hv
      have hvr : v = caterpillarRoot 1 (by omega) := Fin.ext (by omega)
      exact (hv hvr).elim
    · intro v
      have hvr : v = caterpillarRoot 1 (by omega) := Fin.ext (by omega)
      subst v
      exact Relation.ReflTransGen.refl
  · apply Digraph.isRootedTree_iff.mpr
    refine ⟨cat_not_adj_zero (n := n) (by omega), ?_, cat_reach n hn⟩
    exact cat_existsUnique_parent hn

private theorem cat_mem_leaves {n : ℕ} (hn : 2 ≤ n) {v : Fin (2 * n - 1)} :
    v ∈ (caterpillar n).leaves ↔ n - 1 ≤ v.val := by
  rw [Digraph.mem_leaves]
  constructor
  · intro h
    by_contra hv
    have hv' : v.val < n - 1 := by omega
    by_cases hvlast : v.val = n - 2
    · let w : Fin (2 * n - 1) := ⟨2 * n - 2, by omega⟩
      apply h w
      change v.val < n - 1 ∧
        ((w.val = v.val + 1 ∧ w.val < n - 1) ∨ w.val = n - 1 + v.val ∨
          (v.val = n - 2 ∧ w.val = 2 * n - 2))
      dsimp [w]
      exact ⟨hv', Or.inr (Or.inr ⟨hvlast, rfl⟩)⟩
    · have hvnext : v.val + 1 < 2 * n - 1 := by omega
      let w : Fin (2 * n - 1) := ⟨v.val + 1, hvnext⟩
      apply h w
      change v.val < n - 1 ∧
        ((w.val = v.val + 1 ∧ w.val < n - 1) ∨ w.val = n - 1 + v.val ∨
          (v.val = n - 2 ∧ w.val = 2 * n - 2))
      dsimp [w]
      exact ⟨hv', Or.inl ⟨rfl, by omega⟩⟩
  · intro hv w h
    rw [cat_adj] at h
    omega

private theorem cat_children_card (n : ℕ) (hn : 1 ≤ n) (u : Fin (2 * n - 1)) :
    (Finset.univ.filter ((caterpillar n).Adj u)).card = 0 ∨
      (Finset.univ.filter ((caterpillar n).Adj u)).card = 2 := by
  classical
  rcases hn.eq_or_lt with rfl | hn
  · left
    rw [Finset.card_eq_zero]
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false]
    change ¬(u.val < 0 ∧ _)
    omega
  · by_cases hu : u.val < n - 1
    · right
      by_cases hlast : u.val = n - 2
      · let a : Fin (2 * n - 1) := ⟨2 * n - 2, by omega⟩
        let b : Fin (2 * n - 1) := ⟨n - 1 + u.val, by omega⟩
        have hab : a ≠ b := by
          intro h
          have hval := congrArg Fin.val h
          dsimp [a, b] at hval
          omega
        have hchildren : Finset.univ.filter ((caterpillar n).Adj u) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          dsimp [a, b]
          constructor
          · rintro ⟨_, h⟩
            rcases h with h | h | h
            · omega
            · right; apply Fin.ext; exact h
            · left; apply Fin.ext; exact h.2
          · rintro (rfl | rfl)
            · dsimp [a]
              exact ⟨hu, Or.inr (Or.inr ⟨hlast, rfl⟩)⟩
            · dsimp [b]
              exact ⟨hu, Or.inr (Or.inl rfl)⟩
        rw [hchildren]
        simp [hab]
      · have hlt : u.val < n - 2 := by omega
        let a : Fin (2 * n - 1) := ⟨u.val + 1, by omega⟩
        let b : Fin (2 * n - 1) := ⟨n - 1 + u.val, by omega⟩
        have hab : a ≠ b := by
          intro h
          have hval := congrArg Fin.val h
          dsimp [a, b] at hval
          omega
        have hchildren : Finset.univ.filter ((caterpillar n).Adj u) = {a, b} := by
          ext v
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_singleton]
          dsimp [a, b]
          constructor
          · rintro ⟨_, h⟩
            rcases h with h | h | h
            · left; apply Fin.ext; exact h.1
            · right; apply Fin.ext; exact h
            · omega
          · rintro (rfl | rfl)
            · dsimp [a]
              exact ⟨hu, Or.inl ⟨rfl, by omega⟩⟩
            · dsimp [b]
              exact ⟨hu, Or.inr (Or.inl rfl)⟩
        rw [hchildren]
        simp [hab]
    · left
      rw [Finset.card_eq_zero]
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]
      exact fun h => hu h.1

private theorem card_filter_le_val (N a : ℕ) :
    (Finset.univ.filter (fun v : Fin N => a ≤ v.val)).card = N - a := by
  rw [← Finset.card_map Fin.valEmbedding]
  have hmap : (Finset.univ.filter (fun v : Fin N => a ≤ v.val)).map Fin.valEmbedding =
      Finset.Ico a N := by
    ext k
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.valEmbedding_apply, Finset.mem_Ico]
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact ⟨hv, v.isLt⟩
    · rintro ⟨h₁, h₂⟩
      exact ⟨⟨k, h₂⟩, h₁, rfl⟩
  rw [hmap, Nat.card_Ico]

private theorem cat_leaves_card (n : ℕ) (hn : 1 ≤ n) :
    (caterpillar n).leaves.card = n := by
  rcases hn.eq_or_lt with rfl | hn
  · have h : (caterpillar 1).leaves = Finset.univ := by
      ext v
      simp only [Finset.mem_univ, iff_true, Digraph.mem_leaves]
      intro w h
      change v.val < 0 ∧ _ at h
      omega
    rw [h, Finset.card_univ, Fintype.card_fin]
  · classical
    have h : (caterpillar n).leaves =
        Finset.univ.filter (fun v : Fin (2 * n - 1) => n - 1 ≤ v.val) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, cat_mem_leaves hn]
    rw [h, card_filter_le_val]
    omega

private theorem cat_leafDepthMetaconcept_formula (f : ℝ≥0 → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    leafDepthMetaconcept (caterpillar n) (caterpillarRoot n (by omega)) f =
      (∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0) := by
  classical
  let z : Fin (2 * n - 1) := ⟨2 * n - 2, by omega⟩
  have hzleaf : z ∈ (caterpillar n).leaves := (cat_mem_leaves hn).mpr (by
    dsimp [z]
    omega)
  have hzrank : catRank n z = n - 1 := by
    unfold catRank
    dsimp [z]
    split_ifs <;> omega
  have hsum :
      (∑ x ∈ (caterpillar n).leaves.erase z,
        f (leafDepth (caterpillar n) (caterpillarRoot n (by omega)) x : ℝ≥0)) =
        ∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0) := by
    apply Finset.sum_bij (fun x _ => catRank n x)
    · intro x hx
      have hxleaf : x ∈ (caterpillar n).leaves := Finset.mem_of_mem_erase hx
      have hxval := (cat_mem_leaves hn).mp hxleaf
      have hxne : x ≠ z := (Finset.mem_erase.mp hx).1
      have hxlast : x.val ≠ 2 * n - 2 := by
        intro h
        apply hxne
        apply Fin.ext
        exact h
      unfold catRank
      dsimp [z] at hxne
      simp only [Finset.mem_Ico]
      split_ifs <;> omega
    · intro x hx y hy hxy
      have hxleaf := (cat_mem_leaves hn).mp (Finset.mem_of_mem_erase hx)
      have hyleaf := (cat_mem_leaves hn).mp (Finset.mem_of_mem_erase hy)
      have hxlast : x.val ≠ 2 * n - 2 := by
        intro h
        exact (Finset.mem_erase.mp hx).1 (Fin.ext h)
      have hylast : y.val ≠ 2 * n - 2 := by
        intro h
        exact (Finset.mem_erase.mp hy).1 (Fin.ext h)
      unfold catRank at hxy
      split_ifs at hxy <;> omega
    · intro i hi
      have hi' := Finset.mem_Ico.mp hi
      let x : Fin (2 * n - 1) := ⟨n - 2 + i, by omega⟩
      have hxleaf : x ∈ (caterpillar n).leaves := (cat_mem_leaves hn).mpr (by
        dsimp [x]
        omega)
      have hxne : x ≠ z := by
        intro h
        have hval := congrArg Fin.val h
        dsimp [x, z] at hval
        omega
      refine ⟨x, Finset.mem_erase.mpr ⟨hxne, hxleaf⟩, ?_⟩
      unfold catRank
      dsimp [x]
      split_ifs <;> omega
    · intro x hx
      rw [cat_leafDepth hn]
  unfold leafDepthMetaconcept
  calc
    (∑ x ∈ (caterpillar n).leaves,
      f (leafDepth (caterpillar n) (caterpillarRoot n (by omega)) x : ℝ≥0)) =
        (∑ x ∈ (caterpillar n).leaves.erase z,
          f (leafDepth (caterpillar n) (caterpillarRoot n (by omega)) x : ℝ≥0)) +
            f (leafDepth (caterpillar n) (caterpillarRoot n (by omega)) z : ℝ≥0) :=
      (Finset.sum_erase_add _ _ hzleaf).symm
    _ = (∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0) := by
      rw [hsum, cat_leafDepth hn, hzrank]

private theorem f_nat_mono (f : ℝ≥0 → ℝ) (hmono : StrictMonoOn f (Set.Ici 1))
    {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : f (a : ℝ≥0) ≤ f (b : ℝ≥0) := by
  apply hmono.monotoneOn
  · change (1 : ℝ≥0) ≤ (a : ℝ≥0)
    exact_mod_cast ha
  · change (1 : ℝ≥0) ≤ (b : ℝ≥0)
    exact_mod_cast ha.trans hab
  · exact_mod_cast hab

private theorem convex_adjacent_increment (f : ℝ≥0 → ℝ)
    (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f) (t : ℕ) (ht : 1 ≤ t) :
    f ((t + 1 : ℕ) : ℝ≥0) - f (t : ℝ≥0) ≤
      f ((t + 2 : ℕ) : ℝ≥0) - f ((t + 1 : ℕ) : ℝ≥0) := by
  rcases hconvex with ⟨-, hconvex⟩
  have h := hconvex (show (1 : ℝ≥0) ≤ (t : ℝ≥0) by exact_mod_cast ht)
    (show (1 : ℝ≥0) ≤ ((t + 2 : ℕ) : ℝ≥0) by
      exact_mod_cast (show 1 ≤ t + 2 by omega))
    (a := (1 / 2 : ℝ≥0)) (b := (1 / 2 : ℝ≥0)) (by positivity) (by positivity)
    (by norm_num)
  have hmid : (1 / 2 : ℝ≥0) * (t : ℝ≥0) +
      (1 / 2 : ℝ≥0) * ((t + 2 : ℕ) : ℝ≥0) = ((t + 1 : ℕ) : ℝ≥0) := by
    apply NNReal.eq
    norm_num
    ring
  change f ((1 / 2 : ℝ≥0) * (t : ℝ≥0) +
      (1 / 2 : ℝ≥0) * ((t + 2 : ℕ) : ℝ≥0)) ≤
    (1 / 2 : ℝ) * f (t : ℝ≥0) + (1 / 2 : ℝ) * f ((t + 2 : ℕ) : ℝ≥0) at h
  rw [hmid] at h
  linarith

private theorem convex_increment_mono (f : ℝ≥0 → ℝ)
    (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f) {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    f ((a + 1 : ℕ) : ℝ≥0) - f (a : ℝ≥0) ≤
      f ((b + 1 : ℕ) : ℝ≥0) - f (b : ℝ≥0) := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b hab ih =>
      exact ih.trans (convex_adjacent_increment f hconvex b (ha.trans hab))

private theorem nsmul_le_sum_Ico (f : ℝ≥0 → ℝ) (hmono : StrictMonoOn f (Set.Ici 1))
    {a b : ℕ} (ha : 1 ≤ a) (_hab : a ≤ b) :
    (b - a) • f (a : ℝ≥0) ≤ ∑ i ∈ Finset.Ico a b, f (i : ℝ≥0) := by
  calc
    (b - a) • f (a : ℝ≥0) = (Finset.Ico a b).card • f (a : ℝ≥0) := by
      rw [Nat.card_Ico]
    _ = ∑ _i ∈ Finset.Ico a b, f (a : ℝ≥0) :=
      (Finset.sum_const (s := Finset.Ico a b) (f (a : ℝ≥0))).symm
    _ ≤ ∑ i ∈ Finset.Ico a b, f (i : ℝ≥0) := by
      apply Finset.sum_le_sum
      intro i hi
      exact f_nat_mono f hmono ha (Finset.mem_Ico.mp hi).1

private theorem collapse_increment_le_cat_formula (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f)
    {d m n k : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hdm : d + 1 ≤ m) (hn : n = m + k - 1) :
    k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
      ((∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0)) -
        ((∑ i ∈ Finset.Ico 1 m, f (i : ℝ≥0)) + f ((m - 1 : ℕ) : ℝ≥0)) := by
  have hmn : m ≤ n := by omega
  have hmn' : m ≤ n - 1 := by omega
  have hinc : f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
      f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using
      (convex_increment_mono f hconvex hd (by omega : d ≤ m - 1))
  have hfm : f ((d + 1 : ℕ) : ℝ≥0) ≤ f (m : ℝ≥0) :=
    f_nat_mono f hmono (by omega) hdm
  have hmul : (k - 1) • f ((d + 1 : ℕ) : ℝ≥0) ≤
      (k - 1) • f (m : ℝ≥0) := nsmul_le_nsmul_right hfm (k - 1)
  have hIco := nsmul_le_sum_Ico f hmono (show 1 ≤ m by omega) hmn
  have hnm : n - m = k - 1 := by omega
  rw [hnm] at hIco
  have hlast : f (m : ℝ≥0) ≤ f ((n - 1 : ℕ) : ℝ≥0) :=
    f_nat_mono f hmono (by omega) hmn'
  have hsubset : Finset.Ico 1 m ⊆ Finset.Ico 1 n := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hdiff : Finset.Ico 1 n \ Finset.Ico 1 m = Finset.Ico m n := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_Ico]
    omega
  have hsplit := Finset.sum_sdiff (s₁ := Finset.Ico 1 m) (s₂ := Finset.Ico 1 n)
    (f := fun i => f (i : ℝ≥0)) hsubset
  rw [hdiff] at hsplit
  have hkexpand (x : ℝ) : k • x = (k - 1) • x + x := by
    rw [show k = (k - 1) + 1 by omega, add_nsmul]
    simp
  have hfirst : k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
      (k - 1) • f (m : ℝ≥0) +
        (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) := by
    rw [hkexpand]
    linarith
  have hsecond : (k - 1) • f (m : ℝ≥0) +
      (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) ≤
      (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
        f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := by
    linarith
  calc
    k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
        (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
          f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := hfirst.trans hsecond
    _ = ((∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0)) -
        ((∑ i ∈ Finset.Ico 1 m, f (i : ℝ≥0)) + f ((m - 1 : ℕ) : ℝ≥0)) := by
      linarith

private theorem star_score_le_cat_formula (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) {n : ℕ} (hn : 2 ≤ n) :
    n • f ((1 : ℕ) : ℝ≥0) ≤
      (∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0) := by
  have hsum := nsmul_le_sum_Ico f hmono (a := 1) (b := n) (by omega) (by omega)
  have hlast : f ((1 : ℕ) : ℝ≥0) ≤ f ((n - 1 : ℕ) : ℝ≥0) :=
    f_nat_mono f hmono (a := 1) (b := n - 1) (by omega) (by omega)
  have hnexpand (x : ℝ) : n • x = (n - 1) • x + x := by
    rw [show n = (n - 1) + 1 by omega, add_nsmul]
    simp
  rw [hnexpand]
  linarith

private theorem star_score_lt_cat_formula (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) {n : ℕ} (hn : 3 ≤ n) :
    n • f ((1 : ℕ) : ℝ≥0) <
      (∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0) := by
  have hsum := nsmul_le_sum_Ico f hmono (a := 1) (b := n) (by omega) (by omega)
  have hlast : f ((1 : ℕ) : ℝ≥0) < f ((n - 1 : ℕ) : ℝ≥0) := by
    apply hmono
    · change (1 : ℝ≥0) ≤ ((1 : ℕ) : ℝ≥0)
      exact_mod_cast (show 1 ≤ (1 : ℕ) by omega)
    · change (1 : ℝ≥0) ≤ ((n - 1 : ℕ) : ℝ≥0)
      exact_mod_cast (show 1 ≤ n - 1 by omega)
    · exact_mod_cast (show 1 < n - 1 by omega)
  have hnexpand (x : ℝ) : n • x = (n - 1) • x + x := by
    rw [show n = (n - 1) + 1 by omega, add_nsmul]
    simp
  rw [hnexpand]
  linarith

private theorem collapse_increment_lt_cat_formula (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f)
    {d m n k : ℕ} (hd : 1 ≤ d) (hm : 2 ≤ m) (hk : 2 ≤ k)
    (hdm : d + 1 ≤ m) (hn : n = m + k - 1) (hstrict : d + 1 < m ∨ 2 < k) :
    k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) <
      ((∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) + f ((n - 1 : ℕ) : ℝ≥0)) -
        ((∑ i ∈ Finset.Ico 1 m, f (i : ℝ≥0)) + f ((m - 1 : ℕ) : ℝ≥0)) := by
  have hmn : m ≤ n := by omega
  have hmn' : m ≤ n - 1 := by omega
  have hinc : f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
      f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := by
    simpa [Nat.sub_add_cancel (show 1 ≤ m by omega)] using
      (convex_increment_mono f hconvex hd (by omega : d ≤ m - 1))
  have hfm : f ((d + 1 : ℕ) : ℝ≥0) ≤ f (m : ℝ≥0) :=
    f_nat_mono f hmono (by omega) hdm
  have hmul : (k - 1) • f ((d + 1 : ℕ) : ℝ≥0) ≤
      (k - 1) • f (m : ℝ≥0) := nsmul_le_nsmul_right hfm (k - 1)
  have hIco := nsmul_le_sum_Ico f hmono (show 1 ≤ m by omega) hmn
  have hnm : n - m = k - 1 := by omega
  rw [hnm] at hIco
  have hlast : f (m : ℝ≥0) ≤ f ((n - 1 : ℕ) : ℝ≥0) :=
    f_nat_mono f hmono (by omega) hmn'
  have hsubset : Finset.Ico 1 m ⊆ Finset.Ico 1 n := by
    intro i hi
    simp only [Finset.mem_Ico] at hi ⊢
    omega
  have hdiff : Finset.Ico 1 n \ Finset.Ico 1 m = Finset.Ico m n := by
    ext i
    simp only [Finset.mem_sdiff, Finset.mem_Ico]
    omega
  have hsplit := Finset.sum_sdiff (s₁ := Finset.Ico 1 m) (s₂ := Finset.Ico 1 n)
    (f := fun i => f (i : ℝ≥0)) hsubset
  rw [hdiff] at hsplit
  have hkexpand (x : ℝ) : k • x = (k - 1) • x + x := by
    rw [show k = (k - 1) + 1 by omega, add_nsmul]
    simp
  rcases hstrict with hdlt | hklt
  · have hfm' : f ((d + 1 : ℕ) : ℝ≥0) < f (m : ℝ≥0) := by
      apply hmono
      · change (1 : ℝ≥0) ≤ ((d + 1 : ℕ) : ℝ≥0)
        exact_mod_cast (show 1 ≤ d + 1 by omega)
      · change (1 : ℝ≥0) ≤ (m : ℝ≥0)
        exact_mod_cast (show 1 ≤ m by omega)
      · exact_mod_cast hdlt
    have hmul' : (k - 1) • f ((d + 1 : ℕ) : ℝ≥0) <
        (k - 1) • f (m : ℝ≥0) := by
      simp only [nsmul_eq_mul]
      exact mul_lt_mul_of_pos_left hfm' (by exact_mod_cast (show 0 < k - 1 by omega))
    have hfirst : k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) <
        (k - 1) • f (m : ℝ≥0) +
          (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) := by
      rw [hkexpand]
      linarith
    have hsecond : (k - 1) • f (m : ℝ≥0) +
        (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) ≤
        (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
          f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := by
      linarith
    calc
      _ < (k - 1) • f (m : ℝ≥0) +
          (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) := hfirst
      _ ≤ (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
          f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := hsecond
      _ = _ := by linarith
  · have hlast' : f (m : ℝ≥0) < f ((n - 1 : ℕ) : ℝ≥0) := by
      apply hmono
      · change (1 : ℝ≥0) ≤ (m : ℝ≥0)
        exact_mod_cast (show 1 ≤ m by omega)
      · change (1 : ℝ≥0) ≤ ((n - 1 : ℕ) : ℝ≥0)
        exact_mod_cast (show 1 ≤ n - 1 by omega)
      · exact_mod_cast (show m < n - 1 by omega)
    have hfirst : k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) ≤
        (k - 1) • f (m : ℝ≥0) +
          (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) := by
      rw [hkexpand]
      linarith
    have hsecond : (k - 1) • f (m : ℝ≥0) +
        (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) <
        (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
          f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := by
      linarith
    calc
      _ ≤ (k - 1) • f (m : ℝ≥0) +
          (f (m : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0)) := hfirst
      _ < (∑ i ∈ Finset.Ico m n, f (i : ℝ≥0)) +
          f ((n - 1 : ℕ) : ℝ≥0) - f ((m - 1 : ℕ) : ℝ≥0) := hsecond
      _ = _ := by linarith

private def extendLast (m : ℕ) (hm : 2 ≤ m) (j : Fin (2 * m - 1)) :
    Fin (2 * (m + 1) - 1) :=
  ⟨if j.val < m - 1 then j.val else if j.val = 2 * m - 2 then m - 1 else j.val + 1,
    by split_ifs <;> omega⟩

private theorem extendLast_lt (m : ℕ) (hm : 2 ≤ m) (j : Fin (2 * m - 1)) :
    (extendLast m hm j).val < 2 * m - 1 := by
  change (if j.val < m - 1 then j.val else
    if j.val = 2 * m - 2 then m - 1 else j.val + 1) < 2 * m - 1
  split_ifs <;> omega

private theorem extendLast_injective (m : ℕ) (hm : 2 ≤ m) :
    Function.Injective (extendLast m hm) := by
  intro a b hab
  apply Fin.ext
  have hv := congrArg Fin.val hab
  change (if a.val < m - 1 then a.val else
      if a.val = 2 * m - 2 then m - 1 else a.val + 1) =
    (if b.val < m - 1 then b.val else
      if b.val = 2 * m - 2 then m - 1 else b.val + 1) at hv
  split_ifs at hv <;> omega

private def catLast (m : ℕ) (hm : 1 ≤ m) : Fin (2 * m - 1) :=
  ⟨2 * m - 2, by omega⟩

private def deepSwap (m : ℕ) (hm : 1 ≤ m) (q j : Fin (2 * m - 1)) : Fin (2 * m - 1) :=
  if j = q then catLast m hm else if j = catLast m hm then q else j

private theorem deepSwap_involutive (m : ℕ) (hm : 1 ≤ m) (q : Fin (2 * m - 1)) :
    Function.LeftInverse (deepSwap m hm q) (deepSwap m hm q) := by
  intro j
  by_cases hqlast : q = catLast m hm
  · rw [hqlast]
    by_cases hjlast : j = catLast m hm <;> simp [deepSwap, hjlast]
  · by_cases hjq : j = q
    · subst j
      simp [deepSwap]
    · by_cases hjlast : j = catLast m hm
      · subst j
        simp [deepSwap]
      · simp [deepSwap, hjq, hjlast]

private theorem deepSwap_injective (m : ℕ) (hm : 1 ≤ m) (q : Fin (2 * m - 1)) :
    Function.Injective (deepSwap m hm q) :=
  (deepSwap_involutive m hm q).injective

private theorem deepSwap_surjective (m : ℕ) (hm : 1 ≤ m) (q : Fin (2 * m - 1)) :
    Function.Surjective (deepSwap m hm q) :=
  (deepSwap_involutive m hm q).surjective

private theorem deepSwap_adj (m : ℕ) (hm : 2 ≤ m) {q : Fin (2 * m - 1)}
    (hq : q.val = 2 * m - 3 ∨ q.val = 2 * m - 2) (u v : Fin (2 * m - 1)) :
    (caterpillar m).Adj u v ↔
      (caterpillar m).Adj (deepSwap m (by omega) q u) (deepSwap m (by omega) q v) := by
  rcases hq with hq | hq
  · let s : Fin (2 * m - 1) := ⟨2 * m - 3, by omega⟩
    let z : Fin (2 * m - 1) := catLast m (by omega)
    have hqeq : q = s := Fin.ext hq
    rw [hqeq]
    have hsz : s ≠ z := by
      intro h
      have hv := congrArg Fin.val h
      dsimp [s, z, catLast] at hv
      omega
    by_cases hus : u = s
    · subst u
      have hsout : ∀ w, ¬(caterpillar m).Adj s w := by
        intro w
        rw [cat_adj]
        dsimp [s]
        omega
      rw [show deepSwap m (by omega) s s = z by simp [deepSwap, z]]
      have hzout : ∀ w, ¬(caterpillar m).Adj z w := by
        intro w
        rw [cat_adj]
        dsimp [z, catLast]
        omega
      exact ⟨fun h => (hsout v h).elim, fun h => (hzout _ h).elim⟩
    · by_cases huz : u = z
      · subst u
        have hzout : ∀ w, ¬(caterpillar m).Adj z w := by
          intro w
          rw [cat_adj]
          dsimp [z, catLast]
          omega
        rw [show deepSwap m (by omega) s z = s by simp [deepSwap, z]]
        have hsout : ∀ w, ¬(caterpillar m).Adj s w := by
          intro w
          rw [cat_adj]
          dsimp [s]
          omega
        exact ⟨fun h => (hzout v h).elim, fun h => (hsout _ h).elim⟩
      · have hu : deepSwap m (by omega) s u = u := by simp [deepSwap, hus, huz, z]
        rw [hu]
        by_cases hvs : v = s
        · subst v
          rw [show deepSwap m (by omega) s s = z by simp [deepSwap, z]]
          rw [cat_adj, cat_adj]
          dsimp [s, z, catLast]
          omega
        · by_cases hvz : v = z
          · subst v
            rw [show deepSwap m (by omega) s z = s by simp [deepSwap, z]]
            rw [cat_adj, cat_adj]
            dsimp [s, z, catLast]
            omega
          · rw [show deepSwap m (by omega) s v = v by simp [deepSwap, hvs, hvz, z]]
  · have hqeq : q = catLast m (by omega) := Fin.ext hq
    rw [hqeq]
    have hid : ∀ x, deepSwap m (by omega) (catLast m (by omega)) x = x := by
      intro x
      by_cases hx : x = catLast m (by omega) <;> simp [deepSwap, hx]
    rw [hid u, hid v]

private theorem extendLast_surjective_below (m : ℕ) (hm : 2 ≤ m)
    (y : Fin (2 * (m + 1) - 1)) (hy : y.val < 2 * m - 1) :
    ∃ j : Fin (2 * m - 1), extendLast m hm j = y := by
  by_cases hyint : y.val < m - 1
  · let j : Fin (2 * m - 1) := ⟨y.val, by omega⟩
    refine ⟨j, ?_⟩
    apply Fin.ext
    change (if j.val < m - 1 then j.val else
      if j.val = 2 * m - 2 then m - 1 else j.val + 1) = y.val
    dsimp [j]
    simp [hyint]
  by_cases hycenter : y.val = m - 1
  · let j : Fin (2 * m - 1) := ⟨2 * m - 2, by omega⟩
    refine ⟨j, ?_⟩
    apply Fin.ext
    change (if j.val < m - 1 then j.val else
      if j.val = 2 * m - 2 then m - 1 else j.val + 1) = y.val
    dsimp [j]
    split_ifs <;> omega
  · let j : Fin (2 * m - 1) := ⟨y.val - 1, by omega⟩
    refine ⟨j, ?_⟩
    apply Fin.ext
    change (if j.val < m - 1 then j.val else
      if j.val = 2 * m - 2 then m - 1 else j.val + 1) = y.val
    dsimp [j]
    split_ifs <;> omega

private theorem extendLast_adj (m : ℕ) (hm : 2 ≤ m) (u v : Fin (2 * m - 1)) :
    (caterpillar m).Adj u v ↔
      (caterpillar (m + 1)).Adj (extendLast m hm u) (extendLast m hm v) := by
  rw [cat_adj, cat_adj]
  change (u.val < m - 1 ∧
      ((v.val = u.val + 1 ∧ v.val < m - 1) ∨ v.val = m - 1 + u.val ∨
        (u.val = m - 2 ∧ v.val = 2 * m - 2))) ↔
    ((if u.val < m - 1 then u.val else
      if u.val = 2 * m - 2 then m - 1 else u.val + 1) < m ∧
      (((if v.val < m - 1 then v.val else
          if v.val = 2 * m - 2 then m - 1 else v.val + 1) =
          (if u.val < m - 1 then u.val else
            if u.val = 2 * m - 2 then m - 1 else u.val + 1) + 1 ∧
        (if v.val < m - 1 then v.val else
          if v.val = 2 * m - 2 then m - 1 else v.val + 1) < m) ∨
       (if v.val < m - 1 then v.val else
          if v.val = 2 * m - 2 then m - 1 else v.val + 1) =
          m + (if u.val < m - 1 then u.val else
            if u.val = 2 * m - 2 then m - 1 else u.val + 1) ∨
       ((if u.val < m - 1 then u.val else
          if u.val = 2 * m - 2 then m - 1 else u.val + 1) = m - 1 ∧
        (if v.val < m - 1 then v.val else
          if v.val = 2 * m - 2 then m - 1 else v.val + 1) = 2 * m)))
  split_ifs <;> omega

private abbrev ChildVertex {V : Type u} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (c : V) : Type u :=
  {x : V // x ∈ children G c}

private noncomputable def extendTwo {V : Type u} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (c : V) (ec : ChildVertex G c ≃ Fin 2) (x : V) : Fin 3 := by
  classical
  by_cases hx : x ∈ children G c
  · exact ⟨1 + (ec ⟨x, hx⟩).val, by have := (ec ⟨x, hx⟩).isLt; omega⟩
  · exact ⟨0, by omega⟩

private theorem extendTwo_of_child {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} (ec : ChildVertex G c ≃ Fin 2) {x : V}
    (hx : x ∈ children G c) : (extendTwo G c ec x).val = 1 + (ec ⟨x, hx⟩).val := by
  unfold extendTwo
  simp [hx]

private theorem extendTwo_of_not_child {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} (ec : ChildVertex G c ≃ Fin 2) {x : V}
    (hx : x ∉ children G c) : (extendTwo G c ec x).val = 0 := by
  unfold extendTwo
  simp [hx]

private theorem extendTwo_bijective {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} (hc : c ∉ children G c)
    (honly : ∀ x, x ∉ children G c → x = c)
    (ec : ChildVertex G c ≃ Fin 2) : Function.Bijective (extendTwo G c ec) := by
  classical
  constructor
  · intro x y hxy
    by_cases hx : x ∈ children G c
    · by_cases hy : y ∈ children G c
      · have hv := congrArg Fin.val hxy
        rw [extendTwo_of_child ec hx, extendTwo_of_child ec hy] at hv
        have hec : ec ⟨x, hx⟩ = ec ⟨y, hy⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (ec.injective hec)
      · have hv := congrArg Fin.val hxy
        rw [extendTwo_of_child ec hx, extendTwo_of_not_child ec hy] at hv
        have hi := (ec ⟨x, hx⟩).isLt
        omega
    · by_cases hy : y ∈ children G c
      · have hv := congrArg Fin.val hxy
        rw [extendTwo_of_not_child ec hx, extendTwo_of_child ec hy] at hv
        have hi := (ec ⟨y, hy⟩).isLt
        omega
      · exact (honly x hx).trans (honly y hy).symm
  · intro y
    by_cases hy : y.val = 0
    · refine ⟨c, ?_⟩
      apply Fin.ext
      rw [extendTwo_of_not_child ec hc]
      exact hy.symm
    · let i : Fin 2 := ⟨y.val - 1, by have := y.isLt; omega⟩
      obtain ⟨x, hx⟩ := ec.surjective i
      refine ⟨x.1, ?_⟩
      apply Fin.ext
      rw [extendTwo_of_child ec x.2, hx]
      dsimp [i]
      have := y.isLt
      omega

private theorem extendTwo_adj {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hroot : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) (honly : ∀ x, x ∉ children G c → x = c)
    (ec : ChildVertex G c ≃ Fin 2) (u v : V) :
    G.Adj u v ↔ (caterpillar 2).Adj (extendTwo G c ec u) (extendTwo G c ec v) := by
  classical
  by_cases hu : u ∈ children G c
  · have huleaf := Digraph.mem_leaves.mp (hchildren hu)
    constructor
    · exact fun huv => (huleaf v huv).elim
    · intro huv
      rw [cat_adj] at huv
      have huval := extendTwo_of_child ec hu
      have hi := (ec ⟨u, hu⟩).isLt
      omega
  · have huc := honly u hu
    subst u
    by_cases hv : v ∈ children G c
    · have hcv : G.Adj c v := by simpa [children] using hv
      constructor
      · intro _
        rw [cat_adj]
        have hcval := extendTwo_of_not_child ec hu
        have hvval := extendTwo_of_child ec hv
        have hi := (ec ⟨v, hv⟩).isLt
        omega
      · intro _
        exact hcv
    · have hvc := honly v hv
      subst v
      constructor
      · intro hcc
        exact (hroot.1 c (.single hcc)).elim
      · intro hcc
        rw [cat_adj] at hcc
        have hcval := extendTwo_of_not_child ec hu
        omega

private theorem extend_two_iso {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hroot : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) (hk : (children G c).card = 2)
    (eP : PrunedVertex G c ≃ Fin 1) :
    ∃ e : V ≃ Fin 3, e r = caterpillarRoot 2 (by omega) ∧
      ∀ u v, G.Adj u v ↔ (caterpillar 2).Adj (e u) (e v) := by
  classical
  have honly : ∀ x, x ∉ children G c → x = c := by
    intro x hx
    have heq : eP (⟨x, hx⟩ : PrunedVertex G c) =
        eP ⟨c, self_not_mem_children hroot⟩ := Subsingleton.elim _ _
    exact congrArg Subtype.val (eP.injective heq)
  have hcard : Fintype.card (ChildVertex G c) = 2 := by
    rw [Fintype.card_coe]
    exact hk
  let ec : ChildVertex G c ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let e : V ≃ Fin 3 := Equiv.ofBijective (extendTwo G c ec)
    (extendTwo_bijective (self_not_mem_children hroot) honly ec)
  refine ⟨e, ?_, ?_⟩
  · change extendTwo G c ec r = caterpillarRoot 2 (by omega)
    apply Fin.ext
    rw [extendTwo_of_not_child ec (root_not_mem_children hroot)]
    rfl
  · exact extendTwo_adj hroot hchildren honly ec

private noncomputable def extendCherry {V : Type u} [Fintype V] (G : Digraph V)
    [DecidableRel G.Adj] (c : V) (m : ℕ) (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1)) (q : Fin (2 * m - 1))
    (ec : ChildVertex G c ≃ Fin 2) (x : V) : Fin (2 * (m + 1) - 1) := by
  classical
  by_cases hx : x ∈ children G c
  · exact ⟨2 * m - 1 + (ec ⟨x, hx⟩).val, by have := (ec ⟨x, hx⟩).isLt; omega⟩
  · exact extendLast m hm (deepSwap m (by omega) q (eP ⟨x, hx⟩))

private theorem extendCherry_of_child {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} {m : ℕ} (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1)) (q : Fin (2 * m - 1))
    (ec : ChildVertex G c ≃ Fin 2) {x : V} (hx : x ∈ children G c) :
    (extendCherry G c m hm eP q ec x).val = 2 * m - 1 + (ec ⟨x, hx⟩).val := by
  unfold extendCherry
  simp [hx]

private theorem extendCherry_of_not_child {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} {m : ℕ} (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1)) (q : Fin (2 * m - 1))
    (ec : ChildVertex G c ≃ Fin 2) {x : V} (hx : x ∉ children G c) :
    extendCherry G c m hm eP q ec x = extendLast m hm (deepSwap m (by omega) q (eP ⟨x, hx⟩)) := by
  unfold extendCherry
  simp [hx]

private theorem extendCherry_bijective {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {c : V} {m : ℕ} (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1)) (q : Fin (2 * m - 1))
    (ec : ChildVertex G c ≃ Fin 2) :
    Function.Bijective (extendCherry G c m hm eP q ec) := by
  classical
  constructor
  · intro x y hxy
    by_cases hx : x ∈ children G c
    · by_cases hy : y ∈ children G c
      · have hv := congrArg Fin.val hxy
        rw [extendCherry_of_child hm eP q ec hx, extendCherry_of_child hm eP q ec hy] at hv
        have hec : ec ⟨x, hx⟩ = ec ⟨y, hy⟩ := Fin.ext (by omega)
        exact congrArg Subtype.val (ec.injective hec)
      · have hxval := extendCherry_of_child hm eP q ec hx
        have hyval : (extendCherry G c m hm eP q ec y).val < 2 * m - 1 := by
          rw [extendCherry_of_not_child hm eP q ec hy]
          exact extendLast_lt m hm _
        have hi := (ec ⟨x, hx⟩).isLt
        have := congrArg Fin.val hxy
        omega
    · by_cases hy : y ∈ children G c
      · have hxval : (extendCherry G c m hm eP q ec x).val < 2 * m - 1 := by
          rw [extendCherry_of_not_child hm eP q ec hx]
          exact extendLast_lt m hm _
        have hyval := extendCherry_of_child hm eP q ec hy
        have hi := (ec ⟨y, hy⟩).isLt
        have := congrArg Fin.val hxy
        omega
      · rw [extendCherry_of_not_child hm eP q ec hx,
          extendCherry_of_not_child hm eP q ec hy] at hxy
        have hs := extendLast_injective m hm hxy
        have hp := deepSwap_injective m (by omega) q hs
        exact congrArg Subtype.val (eP.injective hp)
  · intro y
    by_cases hy : y.val < 2 * m - 1
    · obtain ⟨j, hj⟩ := extendLast_surjective_below m hm y hy
      obtain ⟨j', hj'⟩ := deepSwap_surjective m (by omega) q j
      obtain ⟨x, hx⟩ := eP.surjective j'
      refine ⟨x.1, ?_⟩
      rw [extendCherry_of_not_child hm eP q ec x.2, hx, hj', hj]
    · have hy' : y.val = 2 * m - 1 ∨ y.val = 2 * m := by
        have := y.isLt
        omega
      let i : Fin 2 := ⟨y.val - (2 * m - 1), by omega⟩
      obtain ⟨x, hx⟩ := ec.surjective i
      refine ⟨x.1, ?_⟩
      apply Fin.ext
      rw [extendCherry_of_child hm eP q ec x.2, hx]
      dsimp [i]
      omega

private theorem extendCherry_adj {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hroot : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) {m : ℕ} (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1))
    (heroot : eP ⟨r, root_not_mem_children hroot⟩ = caterpillarRoot m (by omega))
    (heAdj : ∀ u v, (prunedGraph G c).Adj u v ↔
      (caterpillar m).Adj (eP u) (eP v))
    (hq : (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 3 ∨
      (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 2)
    (ec : ChildVertex G c ≃ Fin 2) (u v : V) :
    G.Adj u v ↔ (caterpillar (m + 1)).Adj
      (extendCherry G c m hm eP (eP ⟨c, self_not_mem_children hroot⟩) ec u)
      (extendCherry G c m hm eP (eP ⟨c, self_not_mem_children hroot⟩) ec v) := by
  classical
  let q := eP ⟨c, self_not_mem_children hroot⟩
  change G.Adj u v ↔ (caterpillar (m + 1)).Adj
    (extendCherry G c m hm eP q ec u) (extendCherry G c m hm eP q ec v)
  by_cases hu : u ∈ children G c
  · have huleaf := Digraph.mem_leaves.mp (hchildren hu)
    constructor
    · exact fun huv => (huleaf v huv).elim
    · intro huv
      rw [cat_adj] at huv
      simp only [Nat.add_sub_cancel] at huv
      have huval := extendCherry_of_child hm eP q ec hu
      have hi := (ec ⟨u, hu⟩).isLt
      have hltu := huv.1
      rw [huval] at hltu
      omega
  · by_cases hv : v ∈ children G c
    · have hcv : G.Adj c v := by simpa [children] using hv
      have horig : G.Adj u v ↔ u = c := by
        constructor
        · intro huv
          have hvr : v ≠ r := fun h => hroot.2.1 c (h ▸ hcv)
          obtain ⟨p, -, huniq⟩ := hroot.2.2.1 v hvr
          exact (huniq u huv).trans (huniq c hcv).symm
        · intro h
          subst u
          exact hcv
      have hmapc : extendLast m hm
          (deepSwap m (by omega) q (eP ⟨c, self_not_mem_children hroot⟩)) =
          (⟨m - 1, by omega⟩ : Fin (2 * (m + 1) - 1)) := by
        have hswap : deepSwap m (by omega) q (eP ⟨c, self_not_mem_children hroot⟩) =
            catLast m (by omega) := by
          dsimp [q]
          simp [deepSwap]
        rw [hswap]
        apply Fin.ext
        change (if 2 * m - 2 < m - 1 then 2 * m - 2
          else if 2 * m - 2 = 2 * m - 2 then m - 1 else 2 * m - 2 + 1) = m - 1
        split_ifs <;> omega
      have hcenter : extendLast m hm (deepSwap m (by omega) q (eP ⟨u, hu⟩)) =
          (⟨m - 1, by omega⟩ : Fin (2 * (m + 1) - 1)) ↔ u = c := by
        constructor
        · intro h
          have hs := extendLast_injective m hm (h.trans hmapc.symm)
          have hp := deepSwap_injective m (by omega) q hs
          exact congrArg Subtype.val (eP.injective hp)
        · intro h
          subst u
          exact hmapc
      let center : Fin (2 * (m + 1) - 1) := ⟨m - 1, by omega⟩
      have hcvcat : (caterpillar (m + 1)).Adj center
          (extendCherry G c m hm eP q ec v) := by
        rw [cat_adj]
        simp only [Nat.add_sub_cancel]
        have hvval := extendCherry_of_child hm eP q ec hv
        have hiv := (ec ⟨v, hv⟩).isLt
        dsimp [center]
        refine ⟨by omega, ?_⟩
        by_cases hi0 : (ec ⟨v, hv⟩).val = 0
        · right
          left
          rw [hvval]
          omega
        · right
          right
          rw [hvval]
          omega
      have htarget : (caterpillar (m + 1)).Adj
          (extendCherry G c m hm eP q ec u) (extendCherry G c m hm eP q ec v) ↔
          u = c := by
        rw [extendCherry_of_not_child hm eP q ec hu]
        constructor
        · intro h
          have hvr : extendCherry G c m hm eP q ec v ≠
              caterpillarRoot (m + 1) (by omega) := by
            intro heq
            have hvval := extendCherry_of_child hm eP q ec hv
            have hiv := (ec ⟨v, hv⟩).isLt
            have heqv := congrArg Fin.val heq
            rw [hvval] at heqv
            change 2 * m - 1 + (ec ⟨v, hv⟩).val = 0 at heqv
            omega
          obtain ⟨p, -, huniq⟩ := cat_existsUnique_parent (n := m + 1) (by omega)
            (extendCherry G c m hm eP q ec v) hvr
          apply hcenter.mp
          exact (huniq _ h).trans (huniq center hcvcat).symm
        · intro h
          have hcen := hcenter.mpr h
          rw [hcen]
          exact hcvcat
      exact horig.trans htarget.symm
    · rw [extendCherry_of_not_child hm eP q ec hu,
        extendCherry_of_not_child hm eP q ec hv]
      exact (heAdj ⟨u, hu⟩ ⟨v, hv⟩).trans
        ((deepSwap_adj m hm hq (eP ⟨u, hu⟩) (eP ⟨v, hv⟩)).trans
          (extendLast_adj m hm _ _))

private theorem extendCherry_root {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hroot : G.IsRootedTree r) {m : ℕ} (hm : 2 ≤ m)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1))
    (heroot : eP ⟨r, root_not_mem_children hroot⟩ = caterpillarRoot m (by omega))
    (hq : (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 3 ∨
      (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 2)
    (ec : ChildVertex G c ≃ Fin 2) :
    extendCherry G c m hm eP (eP ⟨c, self_not_mem_children hroot⟩) ec r =
      caterpillarRoot (m + 1) (by omega) := by
  let q := eP ⟨c, self_not_mem_children hroot⟩
  change extendCherry G c m hm eP q ec r = caterpillarRoot (m + 1) (by omega)
  rw [extendCherry_of_not_child hm eP q ec (root_not_mem_children hroot), heroot]
  have hq' : q.val = 2 * m - 3 ∨ q.val = 2 * m - 2 := by
    simpa [q] using hq
  have hrootq : caterpillarRoot m (by omega) ≠ q := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = q.val at hv
    rcases hq' with hq' | hq' <;> omega
  have hrootlast : caterpillarRoot m (by omega) ≠ catLast m (by omega) := by
    intro h
    have hv := congrArg Fin.val h
    change 0 = 2 * m - 2 at hv
    omega
  rw [show deepSwap m (by omega) q (caterpillarRoot m (by omega)) =
      caterpillarRoot m (by omega) by simp [deepSwap, hrootq, hrootlast]]
  apply Fin.ext
  change (if 0 < m - 1 then 0 else if 0 = 2 * m - 2 then m - 1 else 1) = 0
  split_ifs <;> omega

private theorem extend_caterpillar_iso {V : Type u} [Fintype V] {G : Digraph V}
    [DecidableRel G.Adj] {r c : V} (hroot : G.IsRootedTree r)
    (hchildren : children G c ⊆ G.leaves) {m : ℕ} (hm : 2 ≤ m)
    (hk : (children G c).card = 2)
    (eP : PrunedVertex G c ≃ Fin (2 * m - 1))
    (heroot : eP ⟨r, root_not_mem_children hroot⟩ = caterpillarRoot m (by omega))
    (heAdj : ∀ u v, (prunedGraph G c).Adj u v ↔
      (caterpillar m).Adj (eP u) (eP v))
    (hq : (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 3 ∨
      (eP ⟨c, self_not_mem_children hroot⟩).val = 2 * m - 2) :
    ∃ e : V ≃ Fin (2 * (m + 1) - 1), e r = caterpillarRoot (m + 1) (by omega) ∧
      ∀ u v, G.Adj u v ↔ (caterpillar (m + 1)).Adj (e u) (e v) := by
  classical
  have hcard : Fintype.card (ChildVertex G c) = 2 := by
    rw [Fintype.card_coe]
    exact hk
  let ec : ChildVertex G c ≃ Fin 2 := Fintype.equivFinOfCardEq hcard
  let e : V ≃ Fin (2 * (m + 1) - 1) :=
    Equiv.ofBijective (extendCherry G c m hm eP
      (eP ⟨c, self_not_mem_children hroot⟩) ec)
      (extendCherry_bijective hm eP (eP ⟨c, self_not_mem_children hroot⟩) ec)
  refine ⟨e, ?_, ?_⟩
  · exact extendCherry_root hroot hm eP heroot hq ec
  · intro u v
    exact extendCherry_adj hroot hchildren hm eP heroot heAdj hq ec u v

private theorem cast_caterpillar_iso {V : Type u} {G : Digraph V}
    {r : V} {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) (hnm : n = m)
    (e : V ≃ Fin (2 * m - 1)) (heroot : e r = caterpillarRoot m hm)
    (heAdj : ∀ u v, G.Adj u v ↔ (caterpillar m).Adj (e u) (e v)) :
    ∃ e' : V ≃ Fin (2 * n - 1), e' r = caterpillarRoot n hn ∧
      ∀ u v, G.Adj u v ↔ (caterpillar n).Adj (e' u) (e' v) := by
  have hfin : 2 * m - 1 = 2 * n - 1 := by omega
  let e' : V ≃ Fin (2 * n - 1) := e.trans (finCongr hfin)
  refine ⟨e', ?_, ?_⟩
  · apply Fin.ext
    have hv := congrArg Fin.val heroot
    change (e r).val = 0 at hv
    change (e' r).val = 0
    simpa [e', finCongr] using hv
  · intro u v
    simpa [e', cat_adj, hnm, finCongr] using heAdj u v

private theorem leafDepthMetaconcept_le_caterpillar (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f) :
    ∀ (n : ℕ) (hn : 1 ≤ n), ∀ {V : Type u} [Fintype V] (G : Digraph V)
      [DecidableRel G.Adj] (r : V), G.IsRootedTree r →
      (∀ v, (children G v).card ≠ 1) → G.leaves.card = n →
      leafDepthMetaconcept G r f ≤
        leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn V instV G instAdj r hroot hbranch hleaves
      classical
      rcases hn.eq_or_lt with rfl | hn
      · have hcatbranch : ∀ v : Fin (2 * 1 - 1), (children (caterpillar 1) v).card ≠ 1 := by
          intro v hv
          rw [children] at hv
          rcases cat_children_card 1 (by omega) v with h | h <;> omega
        rw [leafDepthMetaconcept_one_leaf hroot hbranch hleaves f,
          leafDepthMetaconcept_one_leaf (cat_isRootedTree 1 (by omega)) hcatbranch
            (cat_leaves_card 1 (by omega)) f]
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨c, hcint, -, hkraw, hchildren⟩ :=
          exists_deepest_internal hroot hbranch hleaves hn2
        have hc : c ∉ G.leaves := by
          rw [internalVertices, Finset.mem_sdiff] at hcint
          exact hcint.2
        set k : ℕ := (children G c).card with hkdef
        set m : ℕ := n - k + 1 with hmdef
        have hk : 2 ≤ k := by simpa [k] using hkraw
        have hkn : k ≤ n := by
          rw [← hleaves]
          simpa [k] using Finset.card_le_card hchildren
        have hmpos : 1 ≤ m := by omega
        have hmlt : m < n := by omega
        let rp : PrunedVertex G c := ⟨r, root_not_mem_children hroot⟩
        have hP : (prunedGraph G c).IsRootedTree rp := pruned_isRootedTree hroot hchildren
        have hbranchP : ∀ v, (children (prunedGraph G c) v).card ≠ 1 :=
          pruned_no_unary hroot hbranch
        have hleavesP : (prunedGraph G c).leaves.card = m := by
          have h := pruned_leaves_card hroot hc hchildren
          rw [hleaves] at h
          simpa [m, k] using h
        have hIH := ih m hmlt hmpos (G := prunedGraph G c) rp hP hbranchP hleavesP
        set d : ℕ := leafDepth G r c with hddef
        have hbalance : leafDepthMetaconcept G r f + f (d : ℝ≥0) =
            leafDepthMetaconcept (prunedGraph G c) rp f +
              k • f ((d + 1 : ℕ) : ℝ≥0) := by
          simpa [rp, d, k] using
            pruned_leafDepthMetaconcept_balance hroot hc hchildren f
        have hdcard : d ≤ (internalVertices (prunedGraph G c)).card := by
          have h := leafDepth_le_card_internal hP (pruned_center_is_leaf hroot)
          rw [pruned_leafDepth hroot hchildren] at h
          simpa [d] using h
        have hintP := card_internal_le_leaves_sub_one hP hbranchP
        rw [hleavesP] at hintP
        have hdm : d ≤ m - 1 := hdcard.trans hintP
        by_cases hmone : m = 1
        · have hleavesP1 : (prunedGraph G c).leaves.card = 1 := hleavesP.trans hmone
          have hrleaf := root_mem_leaves_of_one_leaf hP hbranchP hleavesP1
          have hcleaf := pruned_center_is_leaf (c := c) hroot
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hleavesP1
          rw [ha] at hrleaf hcleaf
          simp only [Finset.mem_singleton] at hrleaf hcleaf
          have hcr : c = r := by
            have heq : (⟨c, self_not_mem_children hroot⟩ : PrunedVertex G c) = rp :=
              hcleaf.trans hrleaf.symm
            exact congrArg Subtype.val heq
          have hd0 : d = 0 := by
            subst c
            simp [d, leafDepth_eq_rootedRank hroot, rootedRank_root hroot]
          have hscoreP := leafDepthMetaconcept_one_leaf hP hbranchP hleavesP1 f
          have hnk : n = k := by omega
          have hstar := star_score_le_cat_formula f hmono hn2
          have hcat := cat_leafDepthMetaconcept_formula f hn2
          rw [hcat]
          rw [hscoreP, hd0] at hbalance
          norm_num at hbalance
          have hone : (1 : ℝ≥0) = ((1 : ℕ) : ℝ≥0) := by norm_num
          rw [hone] at hbalance
          rw [hnk] at hstar
          simp only [nsmul_eq_mul] at hstar
          rw [hnk]
          linarith
        · have hm2 : 2 ≤ m := by omega
          have hcne : c ≠ r := by
            intro hcr
            have hrint := root_mem_internal_of_two_leaves hP hleavesP hm2
            have hrnotleaf := mem_internalVertices.mp hrint
            have hrootcenter : rp =
                (⟨c, self_not_mem_children hroot⟩ : PrunedVertex G c) := by
              apply Subtype.ext
              exact hcr.symm
            exact hrnotleaf (hrootcenter ▸ pruned_center_is_leaf (c := c) hroot)
          have hdpos : 1 ≤ d := by
            rw [hddef, leafDepth_eq_rootedRank hroot]
            exact rootedRank_pos_of_ne hroot hcne
          have hinc := collapse_increment_le_cat_formula f hmono hconvex hdpos hm2 hk
            (by omega : d + 1 ≤ m) (by omega : n = m + k - 1)
          have hcatm := cat_leafDepthMetaconcept_formula f hm2
          have hcatn := cat_leafDepthMetaconcept_formula f hn2
          rw [hcatm] at hIH
          rw [hcatn]
          linarith

private theorem equality_implies_caterpillar_iso (f : ℝ≥0 → ℝ)
    (hmono : StrictMonoOn f (Set.Ici 1)) (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f) :
    ∀ (n : ℕ) (hn : 1 ≤ n), ∀ {V : Type u} [Fintype V] (G : Digraph V)
      [DecidableRel G.Adj] (r : V), G.IsRootedTree r →
      (∀ v, (children G v).card ≠ 1) → G.leaves.card = n →
      leafDepthMetaconcept G r f =
        leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f →
      ∃ e : V ≃ Fin (2 * n - 1), e r = caterpillarRoot n hn ∧
        ∀ u v, G.Adj u v ↔ (caterpillar n).Adj (e u) (e v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro hn V instV G instAdj r hroot hbranch hleaves heq
      classical
      rcases hn.eq_or_lt with rfl | hn
      · exact rootedTree_singleton_iso hroot hbranch hleaves
      · have hn2 : 2 ≤ n := by omega
        obtain ⟨c, hcint, -, hkraw, hchildren⟩ :=
          exists_deepest_internal hroot hbranch hleaves hn2
        have hc : c ∉ G.leaves := by
          rw [internalVertices, Finset.mem_sdiff] at hcint
          exact hcint.2
        set k : ℕ := (children G c).card with hkdef
        set m : ℕ := n - k + 1 with hmdef
        have hk : 2 ≤ k := by simpa [k] using hkraw
        have hkn : k ≤ n := by
          rw [← hleaves]
          simpa [k] using Finset.card_le_card hchildren
        have hmpos : 1 ≤ m := by omega
        have hmlt : m < n := by omega
        let rp : PrunedVertex G c := ⟨r, root_not_mem_children hroot⟩
        let cp : PrunedVertex G c := ⟨c, self_not_mem_children hroot⟩
        have hP : (prunedGraph G c).IsRootedTree rp := pruned_isRootedTree hroot hchildren
        have hbranchP : ∀ v, (children (prunedGraph G c) v).card ≠ 1 :=
          pruned_no_unary hroot hbranch
        have hleavesP : (prunedGraph G c).leaves.card = m := by
          have h := pruned_leaves_card hroot hc hchildren
          rw [hleaves] at h
          simpa [m, k] using h
        set d : ℕ := leafDepth G r c with hddef
        have hbalance : leafDepthMetaconcept G r f + f (d : ℝ≥0) =
            leafDepthMetaconcept (prunedGraph G c) rp f +
              k • f ((d + 1 : ℕ) : ℝ≥0) := by
          simpa [rp, d, k] using
            pruned_leafDepthMetaconcept_balance hroot hc hchildren f
        have hdcard : d ≤ (internalVertices (prunedGraph G c)).card := by
          have h := leafDepth_le_card_internal hP (pruned_center_is_leaf hroot)
          rw [pruned_leafDepth hroot hchildren] at h
          simpa [d, cp] using h
        have hintP := card_internal_le_leaves_sub_one hP hbranchP
        rw [hleavesP] at hintP
        have hdm : d ≤ m - 1 := hdcard.trans hintP
        by_cases hmone : m = 1
        · have hleavesP1 : (prunedGraph G c).leaves.card = 1 := hleavesP.trans hmone
          have hrleaf := root_mem_leaves_of_one_leaf hP hbranchP hleavesP1
          have hcleaf := pruned_center_is_leaf (c := c) hroot
          obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hleavesP1
          rw [ha] at hrleaf hcleaf
          simp only [Finset.mem_singleton] at hrleaf hcleaf
          have hcr : c = r := by
            have hsub : cp = rp := hcleaf.trans hrleaf.symm
            exact congrArg Subtype.val hsub
          have hd0 : d = 0 := by
            subst c
            simp [d, leafDepth_eq_rootedRank hroot, rootedRank_root hroot]
          have hscoreP := leafDepthMetaconcept_one_leaf hP hbranchP hleavesP1 f
          have hnk : n = k := by omega
          have hcat := cat_leafDepthMetaconcept_formula f hn2
          have hstarEq : n • f ((1 : ℕ) : ℝ≥0) =
              (∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) +
                f ((n - 1 : ℕ) : ℝ≥0) := by
            have heq' := heq
            rw [hcat] at heq'
            rw [hscoreP, hd0] at hbalance
            norm_num at hbalance
            have hone : (1 : ℝ≥0) = ((1 : ℕ) : ℝ≥0) := by norm_num
            rw [hone] at hbalance
            have hbalance' := hbalance
            rw [← hnk] at hbalance'
            simp only [nsmul_eq_mul]
            linarith
          have hnval : n = 2 := by
            by_contra hnne
            have hn3 : 3 ≤ n := by omega
            have hlt := star_score_lt_cat_formula f hmono hn3
            linarith
          have hPeq : leafDepthMetaconcept (prunedGraph G c) rp f =
              leafDepthMetaconcept (caterpillar m) (caterpillarRoot m hmpos) f := by
            have hcatbranch : ∀ v : Fin (2 * m - 1),
                (children (caterpillar m) v).card ≠ 1 := by
              intro v hv
              rw [children] at hv
              rcases cat_children_card m hmpos v with h | h <;> omega
            have hcatleaves : (caterpillar m).leaves.card = 1 := by
              rw [cat_leaves_card m hmpos, hmone]
            have hscoreCat := leafDepthMetaconcept_one_leaf
              (cat_isRootedTree m hmpos) hcatbranch hcatleaves f
            exact hscoreP.trans hscoreCat.symm
          obtain ⟨eP, heroot, heAdj⟩ :=
            ih m hmlt hmpos (prunedGraph G c) rp hP hbranchP hleavesP hPeq
          have hk2 : (children G c).card = 2 := by
            rw [← hkdef]
            omega
          obtain ⟨e2, her2, he2⟩ := extend_two_iso hroot hchildren hk2 (by
            simpa only [hmone, Nat.reduceMul, Nat.reduceSub] using eP)
          exact cast_caterpillar_iso (by omega : 1 ≤ n) (by omega : 1 ≤ 2) hnval e2 her2 he2
        · have hm2 : 2 ≤ m := by omega
          have hcne : c ≠ r := by
            intro hcr
            have hrint := root_mem_internal_of_two_leaves hP hleavesP hm2
            have hrnotleaf := mem_internalVertices.mp hrint
            have hrootcenter : rp = cp := by
              apply Subtype.ext
              exact hcr.symm
            exact hrnotleaf (hrootcenter ▸ pruned_center_is_leaf (c := c) hroot)
          have hdpos : 1 ≤ d := by
            rw [hddef, leafDepth_eq_rootedRank hroot]
            exact rootedRank_pos_of_ne hroot hcne
          have hinc := collapse_increment_le_cat_formula f hmono hconvex hdpos hm2 hk
            (by omega : d + 1 ≤ m) (by omega : n = m + k - 1)
          have hIHle := leafDepthMetaconcept_le_caterpillar f hmono hconvex m hmpos
            (prunedGraph G c) rp hP hbranchP hleavesP
          have hcatm := cat_leafDepthMetaconcept_formula f hm2
          have hcatn := cat_leafDepthMetaconcept_formula f hn2
          rw [hcatm] at hIHle
          have heq' := heq
          rw [hcatn] at heq'
          have hPeqFormula : leafDepthMetaconcept (prunedGraph G c) rp f =
              (∑ i ∈ Finset.Ico 1 m, f (i : ℝ≥0)) +
                f ((m - 1 : ℕ) : ℝ≥0) := by
            linarith
          have hincEq : k • f ((d + 1 : ℕ) : ℝ≥0) - f (d : ℝ≥0) =
              ((∑ i ∈ Finset.Ico 1 n, f (i : ℝ≥0)) +
                f ((n - 1 : ℕ) : ℝ≥0)) -
              ((∑ i ∈ Finset.Ico 1 m, f (i : ℝ≥0)) +
                f ((m - 1 : ℕ) : ℝ≥0)) := by
            linarith
          have hnotstrict : ¬(d + 1 < m ∨ 2 < k) := by
            intro hs
            have hlt := collapse_increment_lt_cat_formula f hmono hconvex hdpos hm2 hk
              (by omega : d + 1 ≤ m) (by omega : n = m + k - 1) hs
            linarith
          have hdeq : d + 1 = m := by omega
          have hkeq : k = 2 := by omega
          have hPeq : leafDepthMetaconcept (prunedGraph G c) rp f =
              leafDepthMetaconcept (caterpillar m) (caterpillarRoot m hmpos) f := by
            rw [hcatm]
            exact hPeqFormula
          obtain ⟨eP, heroot, heAdj⟩ :=
            ih m hmlt hmpos (prunedGraph G c) rp hP hbranchP hleavesP hPeq
          have hcenterDepth : leafDepth (prunedGraph G c) rp cp = d := by
            rw [pruned_leafDepth hroot hchildren]
          have hdepthMap := leafDepth_equiv hP (cat_isRootedTree m hmpos) eP heroot heAdj cp
          have hqdepth : leafDepth (caterpillar m) (caterpillarRoot m hmpos) (eP cp) =
              m - 1 := by
            omega
          rw [cat_leafDepth hm2] at hqdepth
          have hq : (eP cp).val = 2 * m - 3 ∨ (eP cp).val = 2 * m - 2 := by
            unfold catRank at hqdepth
            split_ifs at hqdepth <;> omega
          have hk2 : (children G c).card = 2 := by
            rw [← hkdef]
            exact hkeq
          obtain ⟨e, her, he⟩ :=
            extend_caterpillar_iso hroot hchildren hm2 hk2 eP heroot heAdj hq
          have hnm : n = m + 1 := by omega
          exact cast_caterpillar_iso (by omega : 1 ≤ n) (by omega : 1 ≤ m + 1) hnm e her he

/-- For every `n ≥ 1`, the caterpillar uniquely maximizes the first-order leaf
    depth metaconcept among finite rooted tree shapes with `n` leaves and no vertex
    with exactly one child. Equality holds exactly for root-preserving digraph
    isomorphisms with the caterpillar. Since the caterpillar is binary, the same
    conclusion holds on binary tree shapes by specializing `hbranch` to vertices
    with zero or two children. Finite vertex types represent the source's finite
    trees, and uniqueness concerns unordered, unlabelled shapes. The function is
    strictly increasing and convex on inputs at least one; its value at zero is
    unrestricted, accommodating the singleton case. Convexity uses nonnegative
    real scalars, equivalently the usual real convex combinations on this domain.

    Source: M. Fischer, T. N. Hamann and K. Wicke, "Metaconcepts of rooted tree balance",
    Bulletin of Mathematical Biology 87(9) (2025), 134, Proposition 3.30 and the first
    two parts of its proof (pp. 39–41); Section 2.1 (p. 8),
    https://doi.org/10.1007/s11538-025-01509-y. -/
public theorem caterpillar_uniquely_maximizes_leafDepthMetaconcept
    {V : Type*} [Fintype V] (n : ℕ) (hn : 1 ≤ n) (f : ℝ≥0 → ℝ)
    (hincreasing : StrictMonoOn f (Set.Ici 1))
    (hconvex : ConvexOn ℝ≥0 (Set.Ici 1) f)
    (G : Digraph V) [DecidableRel G.Adj] (r : V)
    (hrooted : G.IsRootedTree r)
    (hbranch : ∀ v, (Finset.univ.filter (G.Adj v)).card ≠ 1)
    (hleaves : G.leaves.card = n) :
    (caterpillar n).IsRootedTree (caterpillarRoot n hn) ∧
    (∀ v, (Finset.univ.filter ((caterpillar n).Adj v)).card = 0 ∨
      (Finset.univ.filter ((caterpillar n).Adj v)).card = 2) ∧
    (caterpillar n).leaves.card = n ∧
    leafDepthMetaconcept G r f ≤
      leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f ∧
    (leafDepthMetaconcept G r f =
        leafDepthMetaconcept (caterpillar n) (caterpillarRoot n hn) f ↔
      ∃ e : V ≃ Fin (2 * n - 1), e r = caterpillarRoot n hn ∧
        ∀ u v, G.Adj u v ↔ (caterpillar n).Adj (e u) (e v)) := by
  have hbranch' : ∀ v, (children G v).card ≠ 1 := by
    simpa [children] using hbranch
  refine ⟨cat_isRootedTree n hn, cat_children_card n hn, cat_leaves_card n hn,
    leafDepthMetaconcept_le_caterpillar f hincreasing hconvex n hn G r hrooted hbranch'
      hleaves, ?_⟩
  constructor
  · exact equality_implies_caterpillar_iso f hincreasing hconvex n hn G r hrooted hbranch'
      hleaves
  · rintro ⟨e, heroot, heAdj⟩
    exact leafDepthMetaconcept_equiv hrooted (cat_isRootedTree n hn) e heroot heAdj f

end WantedExt.Biology.CaterpillarLeafDepthMetaconceptWanted

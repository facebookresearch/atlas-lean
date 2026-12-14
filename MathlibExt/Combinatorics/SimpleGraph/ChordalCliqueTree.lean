/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
public import MathlibExt.Combinatorics.Graph.MengerVertex
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Finset.Max

/-!
# Clique trees of chordal graphs

The bags are all inclusion-maximal cliques, not just the cliques of largest size.
-/
namespace SimpleGraph.CliqueTree
open Finset Function
universe u v
variable {V : Type u} {I : Type v} [Fintype V] [DecidableEq V]

private abbrev sprout (T : SimpleGraph I) (p : I) := T.map Embedding.some ⊔ edge none (some p)

private lemma twig (T : SimpleGraph I) (p : I) : (sprout T p).Adj none (some p) :=
  Or.inr (by simp [edge_adj])

private def oldHom (T : SimpleGraph I) (p : I) : T →g sprout T p where
  toFun := some
  map_rel' a := Or.inl (map_adj_apply' a (Option.some_injective I |>.ne a.ne))

private lemma sprout_tree [Finite I] {T : SimpleGraph I} (h : T.IsTree) (p : I) :
    (sprout T p).IsTree := by
  classical
  let _ := Fintype.ofFinite I
  apply isTree_iff_connected_and_card.mpr; constructor
  · apply (connected_iff_exists_forall_reachable _).mpr; refine ⟨some p, ?_⟩
    rintro (_ | i)
    · exact (twig T p).symm.reachable
    · exact (h.connected p i).map (oldHom T p)
  · rw [Nat.card_eq_fintype_card, ← edgeFinset_card, Nat.card_eq_fintype_card, Fintype.card_option]
    change ((T.map Embedding.some) ⊔ edge none (some p)).edgeFinset.card + 1 = _
    have no : ¬(T.map Embedding.some).Adj none (some p) := fun h => by
      obtain ⟨_, i, j, _, he, _⟩ := h; cases he
    rw [(T.map Embedding.some).card_edgeFinset_sup_edge no (by simp), card_edgeFinset_map,
      h.card_edgeFinset]

private lemma sprout_section {T : SimpleGraph I} (p : I) (a : I → Prop) (b : Option I → Prop)
    (h : (T.induce {i | a i}).Connected) (old : ∀ i, b (some i) ↔ a i) (parent : b none → a p) :
    ((sprout T p).induce {i | b i}).Connected := by
  let f := induceHom (oldHom T p) (s := {i | a i}) (t := {i | b i}) (fun i hi => (old i).mpr hi)
  obtain ⟨i⟩ := h.nonempty; apply (connected_iff_exists_forall_reachable _).mpr; refine ⟨f i, ?_⟩
  rintro ⟨_ | j, hj⟩
  · let q : {i | a i} := ⟨p, parent hj⟩
    exact ((h i q).map f).trans (show ((sprout T p).induce {i | b i}).Adj (f q) ⟨none, hj⟩ from
      (twig T p).symm).reachable
  · exact (h i ⟨j, (old j).mp hj⟩).map f

private structure Model (G : SimpleGraph V) (S : Finset V) where
  Idx : Type u
  finite : Fintype Idx
  T : SimpleGraph Idx
  tree : T.IsTree
  bags : Idx → Finset V
  sub : ∀ i, bags i ⊆ S
  clique : ∀ i, G.IsClique (bags i : Set V)
  cover : ∀ C ⊆ S, G.IsClique (C : Set V) → ∃ i, C ⊆ bags i
  anti : ∀ i j, bags i ⊆ bags j → i = j
  run : ∀ x ∈ S, (T.induce {i | x ∈ bags i}).Connected

private def emptyModel (G : SimpleGraph V) : Model G ∅ where
  Idx := PUnit
  finite := inferInstance
  T := ⊥
  tree := IsTree.of_subsingleton
  bags := fun _ => ∅
  sub := fun _ => Subset.rfl
  clique := fun _ => by simp
  cover := fun _ h _ => ⟨PUnit.unit, h⟩
  anti := fun _ _ _ => Subsingleton.elim ..
  run := fun _ h => (notMem_empty _ h).elim

omit [Fintype V] in
private lemma extend {G : SimpleGraph V} {S : Finset V} {x : V} (fresh : x ∉ S) (M : Model G S)
    (N : Finset V) (memN : ∀ y, y ∈ N ↔ y ∈ S ∧ G.Adj x y) (simplicial : G.IsClique (N : Set V)) :
    Nonempty (Model G (insert x S)) := by
  classical
  let _ := M.finite
  have nS : N ⊆ S := fun y hy => ((memN y).mp hy).1
  obtain ⟨p, hp⟩ := M.cover N nS simplicial
  let K := insert x N
  have clK : G.IsClique (K : Set V) := by
    rw [show (K : Set V) = insert x (N : Set V) from coe_insert .., isClique_insert]
    exact ⟨simplicial, fun y hy _ => ((memN y).mp hy).2⟩
  have kS : K ⊆ insert x S := insert_subset_insert _ nS
  have cut (C : Finset V) (cs : C ⊆ insert x S) (cl : G.IsClique (C : Set V)) :
      C ⊆ K ∨ ∃ i, C ⊆ M.bags i := by
    by_cases xc : x ∈ C
    · left; intro y hy; by_cases yx : y = x
      · exact mem_insert.mpr (Or.inl yx)
      · exact mem_insert.mpr
          (Or.inr ((memN y).mpr ⟨(mem_insert.mp (cs hy)).resolve_left yx, cl xc hy (Ne.symm yx)⟩))
    · right; apply M.cover C _ cl; intro y hy
      exact (mem_insert.mp (cs hy)).resolve_left (fun e => xc (e ▸ hy))
  have miss (i) : x ∉ M.bags i := fun hx => fresh (M.sub i hx)
  have small (i) (h : M.bags i ⊆ K) : M.bags i ⊆ N :=
    fun y hy => (mem_insert.mp (h hy)).resolve_left (fun e => miss i (e ▸ hy))
  -- If the whole attachment clique is already a bag, enlarge it in place. Otherwise
  -- all the old maximal cliques survive, and the new one is a leaf at p.
  by_cases eq : M.bags p = N
  · let B (i : M.Idx) := if i = p then K else M.bags i
    have keep (i) : M.bags i ⊆ B i := by by_cases e : i = p <;> simp [B, e, eq, K]
    refine ⟨⟨M.Idx, M.finite, M.T, M.tree, B, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro i; by_cases e : i = p
      · simpa [B, e] using kS
      · simpa [B, e] using (M.sub i).trans (subset_insert _ _)
    · intro i; by_cases e : i = p
      · simpa [B, e] using clK
      · simpa [B, e] using M.clique i
    · intro C cs cl; rcases cut C cs cl with h | ⟨i, h⟩
      · exact ⟨p, by simpa [B] using h⟩
      · exact ⟨i, h.trans (keep i)⟩
    · intro i j h; by_cases a : i = p <;> by_cases b : j = p
      · exact a.trans b.symm
      · exact (miss j (by
          apply (show K ⊆ M.bags j from by simpa [B, a, b] using h); exact mem_insert_self ..)).elim
      · subst j; apply M.anti; rw [eq]; exact small i (by simpa [B, a] using h)
      · exact M.anti i j (by simpa [B, a, b] using h)
    · intro y hy; rcases mem_insert.mp hy with rfl | hS
      · have onlyP : {i | y ∈ B i} = {p} := by ext i; by_cases e : i = p <;> simp [B, e, K, miss]
        rw [onlyP]; exact Connected.of_subsingleton
      · have yx : y ≠ x := fun e => fresh (e ▸ hS)
        have same : {i | y ∈ B i} = {i | y ∈ M.bags i} := by
          ext i; by_cases e : i = p <;> simp [B, e, K, yx, eq]
        rw [same]; exact M.run y hS
  · let B : Option M.Idx → Finset V := Option.elim' K M.bags
    have more : ¬M.bags p ⊆ N := fun h => eq (Subset.antisymm h hp)
    refine ⟨⟨Option M.Idx, inferInstance, sprout M.T p, sprout_tree M.tree p, B,
      ?_, ?_, ?_, ?_, ?_⟩⟩
    · rintro (_ | i)
      · exact kS
      · exact (M.sub i).trans (subset_insert _ _)
    · rintro (_ | i)
      · exact clK
      · exact M.clique i
    · intro C cs cl; rcases cut C cs cl with h | ⟨i, h⟩
      · exact ⟨none, h⟩
      · exact ⟨some i, h⟩
    · rintro (_ | i) (_ | j) h
      · rfl
      · exact (miss j (h (mem_insert_self ..))).elim
      · have sub := small i h; have same := M.anti i p (sub.trans hp)
        exact (more (same ▸ sub)).elim
      · exact congrArg some (M.anti i j h)
    · intro y hy; rcases mem_insert.mp hy with rfl | hS
      · have onlyN : {i | y ∈ B i} = {none} := by ext i; cases i <;> simp [B, K, miss]
        rw [onlyN]; exact Connected.of_subsingleton
      · apply sprout_section p (fun i => y ∈ M.bags i) (fun i => y ∈ B i)
          (M.run _ hS) (fun _ => Iff.rfl)
        intro hy; exact hp ((mem_insert.mp hy).resolve_left (fun e => fresh (e ▸ hS)))

omit [DecidableEq V] in
private lemma build {G : SimpleGraph V} {n : ℕ} (e : Fin n ≃ V)
    (pe : G.IsPerfectEliminationOrder e) : Nonempty (Model G univ) := by
  classical
  let tail (j : ℕ) := univ.filter fun x : V => j ≤ (e.symm x).val
  have mem (x : V) (j : ℕ) : x ∈ tail j ↔ j ≤ (e.symm x).val := by simp [tail]
  have buildTail (d : ℕ) (le : d ≤ n) : Nonempty (Model G (tail (n - d))) := by
    induction d with
    | zero =>
      have eq : tail n = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr; intro x h
        exact (Nat.not_le_of_gt (e.symm x).isLt) ((mem ..).mp h)
      simpa [eq] using Nonempty.intro (emptyModel G)
    | succ d ih =>
      let i : Fin n := ⟨n - (d + 1), by omega⟩; let x := e i; let S := tail (n - d)
      have ord : i.val + 1 = n - d := by dsimp [i]; omega
      have xord : e.symm x = i := e.symm_apply_apply _
      have fresh : x ∉ S := by rw [show S = tail (n - d) from rfl, mem, xord, ← ord]; omega
      let N := S.filter (G.Adj x)
      have cl : G.IsClique (N : Set V) := by
        intro y hy z hz diff; obtain ⟨ym, xy⟩ := mem_filter.mp hy
        obtain ⟨zm, xz⟩ := mem_filter.mp hz
        have ly := (mem ..).mp ym; have lz := (mem ..).mp zm
        have g := isPerfectEliminationOrder_iff.mp pe (i := i) (j := e.symm y) (k := e.symm z)
          (by change i.val < _; omega)
          (by change i.val < _; omega) (e.symm.injective.ne diff)
        simpa [x] using g (by simpa [x] using xy) (by simpa [x] using xz)
      have eq : tail (n - (d + 1)) = insert x S := by
        ext y; rw [mem, mem_insert]; change i.val ≤ (e.symm y).val ↔ y = x ∨ y ∈ tail (n - d)
        rw [mem, ← ord]; constructor
        · intro h; rcases eq_or_lt_of_le h with h | h
          · exact Or.inl (e.symm.injective (xord ▸ (Fin.ext h.symm)))
          · exact Or.inr h
        · rintro (rfl | h)
          · rw [xord]
          · omega
      rw [eq]; exact extend fresh (ih (by omega)).some N (fun _ => mem_filter) cl
  have all : tail 0 = univ := by ext; simp [tail]
  simpa [all] using buildTail n le_rfl

/-- **Family of maximal cliques.** Take all vertex subsets which form cliques and are
not properly contained in another clique. These are inclusion-maximal sets; different bags
need not have the same size.

Source: Blair and Peyton, [*An Introduction to Chordal Graphs and Clique Trees*, §3.1, pp. 9–11](https://www.osti.gov/servlets/purl/6560471#page=14), for the maximal-clique family. -/
@[expose] public def bags (G : SimpleGraph V) [DecidableRel G.Adj] : Finset (Finset V) :=
  univ.powerset.filter fun C => G.IsClique (C : Set V) ∧
    ∀ D ∈ (univ : Finset V).powerset, G.IsClique (D : Set V) → C ⊆ D → D ⊆ C

private lemma in_bags (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    C ∈ bags G ↔ G.IsClique (C : Set V) ∧
      ∀ D : Finset V, G.IsClique (D : Set V) → C ⊆ D → D ⊆ C := by
  simp [bags]

/-- **Maximal-clique criterion in Mathlib's set language.** The finite bag family contains
exactly the cliques maximal among all sets of vertices, independently of the enumeration.

Source: Blair and Peyton, [§3.1, pp. 9–11](https://www.osti.gov/servlets/purl/6560471#page=14). -/
public theorem mem_bags (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) :
    C ∈ bags G ↔ Maximal G.IsClique (C : Set V) := by
  classical
  rw [in_bags, isMaximalClique_iff]; apply and_congr_right; intro _; constructor
  · intro h D cl sub x hx
    exact h D.toFinset (by simpa using cl) (by simpa using sub) (by simpa using hx)
  · intro h D cl sub; exact h (D : Set V) cl sub

private lemma extend_clique (G : SimpleGraph V) [DecidableRel G.Adj] {C : Finset V}
    (cl : G.IsClique (C : Set V)) : ∃ B ∈ bags G, C ⊆ B := by
  classical
  let L := univ.powerset.filter (fun D : Finset V => G.IsClique (D : Set V) ∧ C ⊆ D)
  have non : C ∈ L := mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _), cl, Subset.rfl⟩
  obtain ⟨B, hB, maxi⟩ := L.exists_max_image Finset.card ⟨_, non⟩
  obtain ⟨cb, sub⟩ := (mem_filter.mp hB).2; refine ⟨B, (in_bags ..).mpr ⟨cb, ?_⟩, sub⟩
  intro D cd le
  exact (eq_of_subset_of_card_le le (maxi D (mem_filter.mpr
     ⟨mem_powerset.mpr (subset_univ _), cd, sub.trans le⟩))).symm.subset

/-- **Clique tree with the induced-subtree property.** The tree vertices are precisely the
maximal cliques. For every graph vertex, the bags containing it induce a connected subgraph
of the tree (hence a subtree). Coverage is not a discretionary choice of bags.

Source: Blair and Peyton, [§3.2, Theorems 3.2–3.3, pp. 12–13](https://www.osti.gov/servlets/purl/6560471#page=16), crediting Buneman, Gavril and Walter. -/
@[expose] public def Realizes (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph ↥(bags G)) : Prop :=
  T.IsTree ∧ ∀ x : V, (T.induce {i | x ∈ i.val}).Connected

private lemma transport_model (G : SimpleGraph V) [DecidableRel G.Adj] (M : Model G univ) :
    ∃ T, Realizes G T := by
  classical
  have maxB (i) : M.bags i ∈ bags G := by
    apply (in_bags ..).mpr; refine ⟨M.clique i, ?_⟩; intro D cl sub
    obtain ⟨j, le⟩ := M.cover D (subset_univ _) cl
    exact (M.anti i j (sub.trans le)) ▸ le
  let f (i : M.Idx) : ↥(bags G) := ⟨M.bags i, maxB i⟩
  have bij : Bijective f := by
    refine ⟨fun i j eq => M.anti i j
      (show M.bags i = M.bags j from congrArg Subtype.val eq).subset, ?_⟩
    rintro ⟨B, hB⟩; obtain ⟨i, le⟩ := M.cover B (subset_univ _) ((in_bags ..).mp hB).1
    exact ⟨i, Subtype.ext (Subset.antisymm (((in_bags ..).mp hB).2 _ (M.clique i) le) le)⟩
  let e := Equiv.ofBijective f bij; let g := Iso.map e M.T
  refine ⟨_, g.isTree_iff.mp M.tree, ?_⟩; intro x
  have sets : Set.BijOn g {i | x ∈ M.bags i} {j | x ∈ j.val} := by
    refine ⟨fun _ h => h, g.injective.injOn, ?_⟩
    intro j hj; obtain ⟨i, rfl⟩ := g.surjective j; exact ⟨i, hj, rfl⟩
  exact (g.induce sets).connected_iff.mp (M.run x (mem_univ _))

/-! ## From connected bags to elimination -/

private structure Cover {V I : Type*} (G : SimpleGraph V) (T : SimpleGraph I)
    (B : I → Finset V) : Prop where
  clique : ∀ i, G.IsClique (B i : Set V)
  vertices : ∀ x, ∃ i, x ∈ B i
  edges : ∀ {x y}, G.Adj x y → ∃ i, x ∈ B i ∧ y ∈ B i
  run : ∀ x, (T.induce {i | x ∈ B i}).Connected

private lemma first_step {J : Type*} {T : SimpleGraph J} {u v : J} (ne : u ≠ v)
    (h : T.Reachable u v) : ∃ z, T.Adj u z := by
  obtain ⟨w⟩ := h; cases w with
  | nil => exact (ne rfl).elim
  | cons a _ => exact ⟨_, a⟩

private lemma map_reach {J K : Type*} {T : SimpleGraph J} {U : SimpleGraph K} (f : J → K)
    (step : ∀ {i j}, T.Adj i j → f i = f j ∨ U.Adj (f i) (f j)) {i j} (r : T.Reachable i j) :
    U.Reachable (f i) (f j) := by
  obtain ⟨p⟩ := r; induction p with
  | nil => exact .rfl
  | cons adj _ ih =>
    rcases step adj with e | a
    · exact e ▸ ih
    · exact a.reachable.trans ih

private lemma simplicial_in_cover {V : Type u} {G : SimpleGraph V} [Nonempty V]
    {I : Type v} [Finite I]
    {T : SimpleGraph I} (tree : T.IsTree) {B : I → Finset V} (h : Cover G T B) :
    ∃ v, G.IsClique (G.neighborSet v) := by
  classical
  let _ := Fintype.ofFinite I
  cases subsingleton_or_nontrivial I with
  | inl s =>
    let v : V := Classical.arbitrary _; obtain ⟨i, vi⟩ := h.vertices v
    exact ⟨v, (h.clique i).subset (fun y adj => by
      obtain ⟨j, _, m⟩ := h.edges adj; exact (Subsingleton.elim j i) ▸ m)⟩
  | inr nt =>
    obtain ⟨l, _, _, one, _⟩ := tree.exists_ne_and_degree_eq_one
    obtain ⟨p, lp, unique⟩ := (degree_eq_one_iff_existsUnique_adj ..).mp one
    by_cases privateVertex : ∃ x ∈ B l, x ∉ B p
    · obtain ⟨x, xl, xp⟩ := privateVertex
      have exclusive {i} (xi : x ∈ B i) : i = l := by
        by_contra diff; have walk := (h.run x).preconnected ⟨l, xl⟩ ⟨i, xi⟩
        obtain ⟨q, adj⟩ := first_step (fun eq => diff (congrArg Subtype.val eq).symm) walk
        exact xp (unique q.val adj ▸ q.prop)
      refine ⟨x, (h.clique l).subset ?_⟩; intro y adj
      obtain ⟨i, xi, yi⟩ := h.edges adj; exact exclusive xi ▸ yi
    · have contained : B l ⊆ B p := by intro x hx; by_contra no; exact privateVertex ⟨x, hx, no⟩
      -- Collapse the redundant leaf onto its parent. Every vertex support remains
      -- connected because the collapse either preserves or contracts each step.
      let J := {i : I // i ≠ l}; let U := T.induce {i | i ≠ l}; let B' (j : J) := B j.val
      let f (i : I) : J := if k : i = l then ⟨p, lp.ne.symm⟩ else ⟨i, k⟩
      have fixed (j : J) : f j.val = j := by simp [f, j.prop]
      have keep (i) : B i ⊆ B' (f i) := by by_cases eq : i = l <;> simp [f, B', eq, contained]
      have step {i j} (adj : T.Adj i j) : f i = f j ∨ U.Adj (f i) (f j) := by
        by_cases il : i = l
        · subst i; obtain rfl := unique j adj; exact Or.inl (by simp [f, lp.ne.symm])
        · by_cases jl : j = l
          · subst j; obtain rfl := unique i adj.symm; exact Or.inl (by simp [f, lp.ne.symm])
          · exact Or.inr (by simpa [f, il, jl, U] using adj)
      have tree' : U.IsTree := by
        refine ⟨?_, tree.isAcyclic.induce _⟩; apply (connected_iff_exists_forall_reachable _).mpr
        refine ⟨⟨p, lp.ne.symm⟩, fun j => ?_⟩
        simpa only [fixed, show f p = ⟨p, lp.ne.symm⟩ from fixed ⟨p, _⟩] using
          map_reach f (U := U) (fun a => step a) (tree.connected (⟨p, lp.ne.symm⟩ : J).val j.val)
      have cover' : Cover G U B' := by
        refine ⟨fun i => h.clique i.val, ?_, ?_, ?_⟩
        · intro x; obtain ⟨i, mem⟩ := h.vertices x; exact ⟨f i, keep i mem⟩
        · intro x y adj; obtain ⟨i, hx, hy⟩ := h.edges adj; exact ⟨f i, keep i hx, keep i hy⟩
        · intro x; let g (i : {i // x ∈ B i}) : {j : J // x ∈ B' j} := ⟨f i.val, keep _ i.prop⟩
          obtain ⟨i⟩ := (h.run x).nonempty; apply (connected_iff_exists_forall_reachable _).mpr
          refine ⟨g i, fun j => ?_⟩
          let jj : {i // x ∈ B i} := ⟨j.val.val, j.prop⟩
          have eq : g jj = j := Subtype.ext (fixed _)
          rw [← eq]; apply map_reach g _ ((h.run x).preconnected i jj)
          intro a b adj; rcases step (show T.Adj a.val b.val from adj) with e | a
          · exact Or.inl (Subtype.ext e)
          · exact Or.inr a
      exact simplicial_in_cover tree' cover'
termination_by Nat.card I
decreasing_by
  classical
  change Nat.card {i : I // i ≠ l} < Nat.card I
  let _ := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  rw [Fintype.card_subtype]; apply lt_of_lt_of_le (card_lt_card ?_) (le_of_eq card_univ)
  exact Finset.ssubset_univ_iff.mpr (fun eq => by have := eq ▸ (mem_univ l); simp at this)

private lemma prepend {G : SimpleGraph V} (x : V) (cl : G.IsClique (G.neighborSet x))
    (tail : (G.induce {y | y ≠ x}).IsChordal) : G.IsChordal := by
  classical
  obtain ⟨n, e, pe⟩ := isChordal_iff_exists_perfectEliminationOrder.mp tail
  let f := (finSuccEquiv' (0 : Fin (n + 1))).trans
    ((Equiv.optionCongr e).trans (Equiv.optionSubtypeNe x))
  have z : f 0 = x := by simp [f, Equiv.optionSubtypeNe]
  have next (i : Fin n) : f i.succ = (e i).val := by
    change (Equiv.optionSubtypeNe x) ((Equiv.optionCongr e) ((finSuccEquiv' 0) i.succ)) = _
    rw [show i.succ = (0 : Fin (n + 1)).succAbove i by simp, finSuccEquiv'_succAbove]; rfl
  apply isChordal_iff_exists_perfectEliminationOrder.mpr
  refine ⟨n + 1, f, isPerfectEliminationOrder_iff.mpr ?_⟩
  intro i j k ij ik jk adj adj'; induction i using Fin.cases with
  | zero => rw [z] at adj adj'; exact cl adj adj' (f.injective.ne jk)
  | succ i =>
    induction j using Fin.cases with
    | zero => exact (Fin.not_lt_zero _ ij).elim
    | succ j =>
      induction k using Fin.cases with
      | zero => exact (Fin.not_lt_zero _ ik).elim
      | succ k =>
        rw [next, next] at adj adj' ⊢
        exact (isPerfectEliminationOrder_iff.mp pe) (Fin.succ_lt_succ_iff.mp ij)
          (Fin.succ_lt_succ_iff.mp ik) (fun eq => jk (congrArg Fin.succ eq)) adj adj'

private lemma chordal_of_cover {V : Type u} [Fintype V] {G : SimpleGraph V}
    {I : Type v} [Finite I] {T : SimpleGraph I} (tree : T.IsTree)
    {B : I → Finset V} (h : Cover G T B) : G.IsChordal := by
  classical
  cases isEmpty_or_nonempty V with
  | inl emp =>
    apply isChordal_iff_exists_perfectEliminationOrder.mpr
    refine ⟨_, (Fintype.equivFin V).symm, isPerfectEliminationOrder_iff.mpr ?_⟩
    intro i; exact isEmptyElim ((Fintype.equivFin V).symm i)
  | inr non =>
    obtain ⟨x, cl⟩ := simplicial_in_cover tree h
    let W := {v : V // v ≠ x}; let H := G.induce {v | v ≠ x}
    let D (i : I) := univ.filter (fun w : W => w.val ∈ B i)
    have mem (i) (w : W) : w ∈ D i ↔ w.val ∈ B i := by simp [D]
    have cover' : Cover H T D := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro i a ha b hb ne
        exact h.clique i ((mem ..).mp ha) ((mem ..).mp hb) (fun eq => ne (Subtype.ext eq))
      · intro a; obtain ⟨i, ha⟩ := h.vertices a.val; exact ⟨i, (mem ..).mpr ha⟩
      · intro a b adj; obtain ⟨i, ha, hb⟩ := h.edges (show G.Adj a.val b.val from adj)
        exact ⟨i, (mem ..).mpr ha, (mem ..).mpr hb⟩
      · intro w; have eq : {i | w ∈ D i} = {i | w.val ∈ B i} := by ext; exact mem ..
        rw [eq]; exact h.run w.val
    exact prepend x cl (chordal_of_cover tree cover')
termination_by Fintype.card V
decreasing_by
  classical
  change Fintype.card {v : V // v ≠ x} < Fintype.card V
  exact Fintype.card_subtype_lt (x := x) (by simp)

/-- **Clique-tree characterization of chordal graphs.** A finite simple graph admits a
perfect elimination order exactly when its distinct maximal cliques are the nodes of a tree
in which the cliques containing each vertex form a connected subtree. For disconnected graphs,
the convention allows disjoint bags to be joined; the empty graph has the empty maximal clique.

Source: Blair and Peyton, [*An Introduction to Chordal Graphs and Clique Trees*, Theorem 3.3, p. 13](https://www.osti.gov/servlets/purl/6560471#page=16), for connected graphs, crediting Buneman, Gavril and Walter. The empty and disconnected
cases with zero-weight links are included here. -/
public theorem characterization (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.IsChordal ↔ ∃ T, Realizes G T := by
  classical
  constructor
  · intro chordal; obtain ⟨_, e, pe⟩ := isChordal_iff_exists_perfectEliminationOrder.mp chordal
    exact transport_model G (build e pe).some
  · rintro ⟨T, tree, run⟩
    refine chordal_of_cover tree (B := fun i : ↥(bags G) => i.val)
      ⟨fun i => ((in_bags ..).mp i.prop).1, ?_, ?_, run⟩
    · intro x; obtain ⟨B, hB, sub⟩ := extend_clique G (C := {x}) (by simp)
      exact ⟨⟨B, hB⟩, sub (mem_singleton_self _)⟩
    · intro x y adj; obtain ⟨B, hB, sub⟩ := extend_clique G (C := {x, y})
        (by simpa using G.isClique_pair.mpr (fun _ => adj))
      exact ⟨⟨B, hB⟩, sub (by simp), sub (by simp)⟩

/-! ## Which trees on the bags work? -/

/-- **Total intersection weight of a tree on bags.** Each unordered tree edge contributes
the cardinality of the intersection of its endpoint bags, counted once. This definition
also makes sense on candidate graphs which are not trees.

Source: Blair and Peyton, [§3.4, Theorem 3.5, pp. 14–16](https://www.osti.gov/servlets/purl/6560471#page=18), for the weighted clique intersection graph. -/
@[expose] public def weight [Fintype I] (T : SimpleGraph I) [DecidableRel T.Adj]
    (B : I → Finset V) : ℕ :=
  ∑ e ∈ T.edgeFinset, Sym2.lift ⟨fun i j => (B i ∩ B j).card,
    fun _ _ => congrArg Finset.card (inter_comm ..)⟩ e

/-- **Intersection-weight upper bound determined by the bags.** A vertex present in $r>0$
bags contributes $r-1$; a vertex absent from every bag contributes zero. In a tree the
edges between bags containing that vertex form a forest with at most this many edges.

Source: Blair and Peyton, [§3.4, Theorem 3.5, pp. 14–16](https://www.osti.gov/servlets/purl/6560471#page=18); the bound follows by counting each vertex separately. -/
@[expose] public def bound [Fintype I] (B : I → Finset V) : ℕ :=
  ∑ x : V, ((univ.filter (fun i => x ∈ B i)).card - 1)

private abbrev containing [Fintype I] (B : I → Finset V) (x : V) := univ.filter fun i => x ∈ B i

private lemma double_count [Fintype I] (T : SimpleGraph I) [DecidableRel T.Adj] (B : I → Finset V) :
    weight T B = ∑ x : V, (T.induce (containing B x : Set I)).edgeFinset.card := by
  classical
  have one (e : Sym2 I) :
      Sym2.lift ⟨fun i j => (B i ∩ B j).card, fun _ _ => congrArg Finset.card (inter_comm ..)⟩ e =
      ∑ x : V, if e.toFinset ⊆ containing B x then 1 else 0 := by
    induction e using Sym2.ind with
    | _ i j =>
      rw [Sym2.lift_mk, ← card_filter]; apply congrArg Finset.card; ext x
      simp [Sym2.toFinset_mk_eq, Finset.insert_subset_iff, Finset.singleton_subset_iff, containing]
  unfold weight; simp_rw [one]; rw [sum_comm]; apply sum_congr rfl; intro x _
  rw [← card_filter, T.card_filter_edgeFinset_toFinset_subset]

private lemma wt_local (T : SimpleGraph I) [DecidableRel T.Adj] (tree : T.IsTree)
    (S : Finset I) (non : S.Nonempty) :
    (T.induce (S : Set I)).edgeFinset.card ≤ S.card - 1 ∧
      ((T.induce (S : Set I)).edgeFinset.card = S.card - 1 ↔ (T.induce (S : Set I)).Connected) := by
  classical
  let F := T.induce (S : Set I); have a := tree.isAcyclic.induce (S : Set I)
  have _ : Nonempty S := ⟨⟨non.choose, non.choose_spec⟩⟩
  have le := a.ncard_edgeSet_add_one_le_card; change F.edgeSet.ncard + 1 ≤ Nat.card S at le
  have edges : F.edgeSet.ncard = F.edgeFinset.card := Set.ncard_eq_toFinset_card' _
  rw [edges, Nat.card_eq_fintype_card, Fintype.card_coe] at le
  change F.edgeFinset.card ≤ S.card - 1 ∧ (F.edgeFinset.card = S.card - 1 ↔ F.Connected)
  refine ⟨by omega, ?_⟩
  constructor
  · intro eq; apply IsTree.connected
    apply isTree_iff_isAcyclic_and_ncard_edgeSet_add_one_eq_card.mpr
    refine ⟨a, ?_⟩; change F.edgeSet.ncard + 1 = Nat.card S
    rw [edges, Nat.card_eq_fintype_card, Fintype.card_coe]; omega
  · intro c; have eq := (show F.IsTree from ⟨c, a⟩).card_edgeFinset
    change F.edgeFinset.card + 1 = Fintype.card S at eq; rw [Fintype.card_coe] at eq; omega

/-- **Sharp weight certificate for connected bag occurrences.** For any tree on a family
covering the graph vertices, its intersection weight is at most the bag bound. It attains
the bound exactly when the bags containing every vertex are connected in the tree.

Source: Blair and Peyton, [§§3.2 and 3.4, Theorems 3.2 and 3.5, pp. 12–16](https://www.osti.gov/servlets/purl/6560471#page=18); here equality is tested by the induced forests, also for arbitrary covering bags. -/
public theorem weight_certificate [Fintype I] (T : SimpleGraph I) [DecidableRel T.Adj]
    (tree : T.IsTree)
    (B : I → Finset V) (cover : ∀ x, ∃ i, x ∈ B i) : weight T B ≤ bound B ∧
    (weight T B = bound B ↔ ∀ x : V, (T.induce {i | x ∈ B i}).Connected) := by
  classical
  let a (x) := (T.induce (containing B x : Set I)).edgeFinset.card
  let b (x) := (containing B x).card - 1
  have spec (x) := wt_local T tree (containing B x) (by
    obtain ⟨i, hi⟩ := cover x; exact ⟨i, mem_filter.mpr ⟨mem_univ _, hi⟩⟩)
  have le (x) : a x ≤ b x := (spec x).1
  have iff (x) : a x = b x ↔ (T.induce {i | x ∈ B i}).Connected := by
    have eq : (containing B x : Set I) = {i | x ∈ B i} := by ext; simp [containing]
    rw [← eq]; exact (spec x).2
  rw [double_count]; change (∑ x, a x) ≤ ∑ x, b x ∧ ((∑ x, a x) = ∑ x, b x ↔ _)
  refine ⟨sum_le_sum (fun x _ => le x), ?_, ?_⟩
  · intro eq x; apply (iff x).mp; by_contra ne
    exact (ne_of_lt (sum_lt_sum (fun i _ => le i) ⟨x, mem_univ _, lt_of_le_of_ne (le x) ne⟩)) eq
  · intro c; exact sum_congr rfl fun x _ => (iff x).mpr (c x)

/-- **Verifying a proposed maximal-clique tree.** Test graph connectivity and the tree
edge count, then compare the total intersection weight to the bound. This avoids checking
connectivity in a different induced graph for every original vertex.

Source: Blair and Peyton, [§3.4, Theorem 3.5, pp. 14–16](https://www.osti.gov/servlets/purl/6560471#page=18), for weighted clique-tree recognition. -/
@[expose] public def check (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph ↥(bags G)) [DecidableRel T.Adj] :=
  decide (T.Connected ∧ T.edgeFinset.card + 1 = (bags G).card ∧
    weight T Subtype.val = bound (Subtype.val : ↥(bags G) → Finset V))

private lemma covered (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :
    ∃ B : ↥(bags G), x ∈ B.val := by
  obtain ⟨B, hB, sub⟩ := extend_clique G (C := {x}) (by simp)
  exact ⟨⟨B, hB⟩, sub (mem_singleton_self _)⟩

/-- **Correctness of the weight checker.** A candidate is accepted precisely when it is
an actual tree on all maximal cliques with the induced-subtree property. In particular a
high-weight nontree is not a certificate.

Source: Blair and Peyton, [§§3.2 and 3.4, pp. 12–16](https://www.osti.gov/servlets/purl/6560471#page=18), for the clique-tree properties. -/
public theorem check_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (T : SimpleGraph ↥(bags G)) [DecidableRel T.Adj] :
    check G T = true ↔ Realizes G T := by
  rw [check, decide_eq_true_eq, Realizes, ← and_assoc]
  have iff : (T.Connected ∧ T.edgeFinset.card + 1 = (bags G).card) ↔ T.IsTree := by
    rw [isTree_iff_connected_and_card, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← edgeFinset_card, Fintype.card_coe]
  rw [iff]; apply and_congr_right; intro tr; exact (weight_certificate T tr _ (covered G)).2

open Classical in
/-- **Maximum-weight trees are exactly the clique trees of a chordal graph.** Among trees
on the maximal cliques, precisely the ones maximizing the sum of adjacent bag-intersection
sizes satisfy running intersection. Comparison is with every candidate tree (ties allowed),
not just with one particular output of an algorithm.

Source: Blair and Peyton, [§3.4, Theorem 3.5, pp. 15–16](https://www.osti.gov/servlets/purl/6560471#page=18), crediting Bernstein and Goodman. Here zero-weight pairs are allowed as candidate edges. -/
public theorem maximum_weight (G : SimpleGraph V) [DecidableRel G.Adj] (ch : G.IsChordal)
    (T : SimpleGraph ↥(bags G)) (tr : T.IsTree) :
    Realizes G T ↔ ∀ U : SimpleGraph ↥(bags G), U.IsTree →
      weight U Subtype.val ≤ weight T Subtype.val := by
  classical
  have cert (U : SimpleGraph ↥(bags G)) (h : U.IsTree) := weight_certificate U h _ (covered G)
  constructor
  · rintro ⟨_, run⟩ U tree; rw [(cert T tr).2.mpr run]; exact (cert U tree).1
  · intro max; obtain ⟨U, ut, run⟩ := (characterization G).mp ch
    exact ⟨tr, (cert T tr).2.mp (le_antisymm (cert T tr).1 ((cert U ut).2.mpr run ▸ max U ut))⟩

/-! ## Paths and the separators on tree edges -/

/-- **Clique intersection along paths.** For a tree on the maximal cliques, the induced-
subtree condition is equivalent to every bag along the unique simple path between two bags
containing their entire intersection. The condition is on simple paths, not arbitrary walks.

Source: Blair and Peyton, [§3.2, Theorem 3.2, p. 12](https://www.osti.gov/servlets/purl/6560471#page=15). -/
public theorem path_criterion (G : SimpleGraph V) [DecidableRel G.Adj] (T : SimpleGraph ↥(bags G))
    (tree : T.IsTree) :
    Realizes G T ↔ ∀ (i j : ↥(bags G)) (p : T.Walk i j), p.IsPath →
      ∀ q ∈ p.support, i.val ∩ j.val ⊆ q.val := by
  classical
  constructor
  · rintro ⟨_, run⟩ i j p path q hq x hx; obtain ⟨xi, xj⟩ := mem_inter.mp hx
    let S := {d : ↥(bags G) | x ∈ d.val}; let f := (Embedding.induce (G := T) S).toHom
    obtain ⟨w, hw⟩ := (run x).exists_isPath ⟨i, xi⟩ ⟨j, xj⟩
    have eq : p = w.map f := congrArg Subtype.val
      ((tree.isAcyclic.subsingleton_path i j).elim ⟨p, path⟩
        ⟨w.map f, hw.map Subtype.val_injective⟩)
    have hq' : q ∈ w.support.map f := (w.support_map f) ▸ (eq ▸ hq : q ∈ (w.map f).support)
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hq'; exact t.prop
  · intro paths; refine ⟨tree, ?_⟩; intro x; obtain ⟨k, hk⟩ := covered G x
    apply (connected_iff_exists_forall_reachable _).mpr; refine ⟨⟨k, hk⟩, fun j => ?_⟩
    obtain ⟨p, hp⟩ := tree.connected.exists_isPath k j.val
    exact ⟨p.induce _ (fun q hq => paths k j.val p hp q hq (mem_inter.mpr ⟨hk, j.prop⟩))⟩

private lemma bag_edge {G : SimpleGraph V} [DecidableRel G.Adj] {x y} (adj : G.Adj x y) :
    ∃ B : ↥(bags G), x ∈ B.val ∧ y ∈ B.val := by
  obtain ⟨B, hB, sub⟩ := extend_clique G (C := {x, y})
    (by simpa using G.isClique_pair.mpr (fun _ => adj))
  exact ⟨⟨B, hB⟩, sub (by simp), sub (by simp)⟩

private lemma hit_edge {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph ↥(bags G)}
    (h : Realizes G T) {i j} (adj : T.Adj i j)
    {x y : V} (hx : x ∈ i.val \ j.val) (hy : y ∈ j.val \ i.val) (p : G.Walk x y) :
    ∃ z ∈ p.support, z ∈ i.val ∩ j.val := by
  classical
  by_contra! avoids; let U := T.deleteEdges {s(i, j)}
  let home (v : V) := (covered G v).choose
  have owns (v) : v ∈ (home v).val := (covered G v).choose_spec
  have stay (v : V) (no : v ∉ i.val ∩ j.val) (a b : ↥(bags G))
      (va : v ∈ a.val) (vb : v ∈ b.val) : U.Reachable a b := by
    let S := {c : ↥(bags G) | v ∈ c.val}
    let f : T.induce S →g U := ⟨Subtype.val, fun {p q} pq => deleteEdges_adj.mpr ⟨pq, by
      intro eq; change s(p.val, q.val) = s(i, j) at eq
      rcases Sym2.eq_iff.mp eq with ⟨e, e'⟩ | ⟨e, e'⟩
      · exact no (mem_inter.mpr ⟨e ▸ p.prop, e' ▸ q.prop⟩)
      · exact no (mem_inter.mpr ⟨e' ▸ q.prop, e ▸ p.prop⟩)⟩⟩
    exact ((h.2 v).preconnected ⟨a, va⟩ ⟨b, vb⟩).map f
  have lift {u w : V} (q : G.Walk u w) (miss : ∀ z ∈ q.support, z ∉ i.val ∩ j.val) :
      U.Reachable (home u) (home w) := by
    induction q with
    | nil => exact .rfl
    | @cons u v w edge rest ih =>
      obtain ⟨B, bu, bv⟩ := bag_edge edge; have skip := miss u (by simp)
      have tail : ∀ z ∈ rest.support, z ∉ i.val ∩ j.val :=
        fun z hz => miss z (List.mem_cons_of_mem _ hz)
      exact ((stay u skip _ B (owns u) bu).trans
        (stay v (tail _ rest.start_mem_support) B _ bv (owns v))).trans (ih tail)
  have ri := stay x (avoids _ p.start_mem_support) i _ (mem_sdiff.mp hx).1 (owns x)
  have rj := stay y (avoids _ p.end_mem_support) _ j (owns y) (mem_sdiff.mp hy).1
  exact (isBridge_iff.mp (isAcyclic_iff_forall_adj_isBridge.mp h.1.isAcyclic adj))
    ((ri.trans (lift p avoids)).trans rj)

open MathlibExt.Combinatorics.SimpleGraph.MengerVertexWanted in
/-- **Edges of a clique tree give minimal separators.** In a tree on the maximal cliques
satisfying running intersection, choose adjacent bags and one vertex in each bag outside
the other. Deleting the intersection separates these two vertices.
Every separating subset of the intersection contains the whole
intersection: restoring any one member restores a two-edge walk. Minimality is by inclusion
for this pair of terminals, not an assertion of minimum cardinality over all separators.

Source: Blair and Peyton, [§4.1, Lemma 5 and the tree-edge direction of Theorem 4.1, pp. 17–18](https://www.osti.gov/servlets/purl/6560471#page=21), for the tree-edge separator. -/
public theorem edge_separator {G : SimpleGraph V} [DecidableRel G.Adj] {T : SimpleGraph ↥(bags G)}
    (h : Realizes G T) {i j} (adj : T.Adj i j)
    {x y : V} (hx : x ∈ i.val \ j.val) (hy : y ∈ j.val \ i.val) :
    Minimal (IsSTVertexCut G x y) (i.val ∩ j.val) := by
  obtain ⟨xi, xj⟩ := mem_sdiff.mp hx; obtain ⟨yj, yi⟩ := mem_sdiff.mp hy
  refine ⟨(isSTVertexCut_iff_walkSeparator ..).mpr
    ⟨fun m => xj (mem_inter.mp m).2, fun m => yi (mem_inter.mp m).1,
      hit_edge h adj hx hy⟩, ?_⟩
  intro S cut _ z hz; by_contra no; obtain ⟨zi, zj⟩ := mem_inter.mp hz
  have xz := ((in_bags ..).mp i.prop).1 xi zi (fun e => xj (e ▸ zj))
  have zy := ((in_bags ..).mp j.prop).1 zj yj (fun e => yi (e ▸ zi))
  obtain ⟨outX, outY, all⟩ := (isSTVertexCut_iff_walkSeparator ..).mp cut
  obtain ⟨v, hv, m⟩ := all (.cons xz (.cons zy .nil))
  simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl|rfl <;> contradiction

/-- **Positive intersections in connected graphs.** If the input graph is connected, the
endpoints of every edge of a clique tree share a graph vertex. Thus a clique tree in the
connected case really is a spanning tree of the clique intersection graph even if initially
candidate trees were allowed to use disjoint bags.

Source: Blair and Peyton, [§3.4 and §4.1, pp. 14–18](https://www.osti.gov/servlets/purl/6560471#page=20), for the clique intersection graph and edge separators. -/
public theorem overlap {G : SimpleGraph V} [DecidableRel G.Adj] (connected : G.Connected)
    {T : SimpleGraph ↥(bags G)} (h : Realizes G T) {i j} (adj : T.Adj i j) :
    (i.val ∩ j.val).Nonempty := by
  classical
  have excl {a b : ↥(bags G)} (diff : a ≠ b) : ∃ x, x ∈ a.val \ b.val := by
    by_contra! no
    have sub : a.val ⊆ b.val := fun x hx => by
      by_contra hb; exact no x (mem_sdiff.mpr ⟨hx, hb⟩)
    exact diff (Subtype.ext (Subset.antisymm sub
      (((in_bags ..).mp a.prop).2 _ ((in_bags ..).mp b.prop).1 sub)))
  obtain ⟨x, hx⟩ := excl adj.ne; obtain ⟨y, hy⟩ := excl adj.ne.symm; obtain ⟨p⟩ := connected x y
  obtain ⟨z, _, inZ⟩ := hit_edge h adj hx hy p; exact ⟨z, inZ⟩

/-- **Finite search for clique-tree certificates.** Enumerate candidate sets of unordered
edges on the maximal cliques. Retain exactly those whose associated simple graph passes the
weight and tree tests. This is an exhaustive search, not a linear-time recognition algorithm.

Source: Blair and Peyton, [§§3.2 and 3.4, Theorems 3.3 and 3.5](https://www.osti.gov/servlets/purl/6560471#page=16); the finite search uses these characterizations. -/
@[expose] public def certificates (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset (Finset (Sym2 ↥(bags G))) :=
  ((⊤ : SimpleGraph ↥(bags G)).edgeFinset.powerset).filter fun E =>
    check G (fromEdgeSet (E : Set _))

/-- **Certificate membership.** The stored edge sets contain no diagonal pairs, and
membership proves the induced-subtree property for the actual graph on the maximal cliques.

Source: Blair and Peyton, [§3.2, Theorem 3.3, p. 13](https://www.osti.gov/servlets/purl/6560471#page=16). -/
public theorem certificate_spec (G : SimpleGraph V) [DecidableRel G.Adj]
    (E : Finset (Sym2 ↥(bags G))) : E ∈ certificates G ↔
    E ⊆ (⊤ : SimpleGraph ↥(bags G)).edgeFinset ∧ Realizes G (fromEdgeSet (E : Set _)) := by
  rw [certificates, mem_filter, mem_powerset, check_spec]

/-- **Decision procedure for chordality.** The test returns true exactly when the input
graph admits a perfect elimination order. Its certificates explicitly list the maximal cliques'
tree edges, not merely a list of input vertices. Disconnected graphs can use edges of weight
zero between disjoint components; for connected inputs every tree edge has positive weight.

Source: Blair and Peyton, [Theorem 3.3, p. 13](https://www.osti.gov/servlets/purl/6560471#page=16), for connected inputs. The implementation also admits zero-intersection links. -/
@[expose] public def recognize (G : SimpleGraph V) [DecidableRel G.Adj] :=
  decide (certificates G).Nonempty

/-- **Correctness of the clique-tree search.** An accepted edge mask yields a tree and
thus a perfect elimination order; a negative result excludes every such order.

Source: Blair and Peyton, [§3.2, Theorem 3.3, p. 13](https://www.osti.gov/servlets/purl/6560471#page=16), for the existence equivalence. -/
public theorem recognize_spec (G : SimpleGraph V) [DecidableRel G.Adj] :
    recognize G = true ↔ G.IsChordal := by
  unfold recognize; rw [decide_eq_true_eq, characterization]; constructor
  · rintro ⟨E, he⟩; exact ⟨_, ((certificate_spec ..).mp he).2⟩
  · classical
    rintro ⟨T, h⟩; refine ⟨T.edgeFinset, (certificate_spec ..).mpr ⟨?_, ?_⟩⟩
    · intro a ha
      exact mem_edgeFinset.mpr (edgeSet_mono (show T ≤ ⊤ from le_top) (mem_edgeFinset.mp ha))
    · rw [coe_edgeFinset, fromEdgeSet_edgeSet]; exact h

end SimpleGraph.CliqueTree

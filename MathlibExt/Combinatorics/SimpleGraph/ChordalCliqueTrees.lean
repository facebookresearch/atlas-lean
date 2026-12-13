/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.PerfectElimination
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Data.List.NodupEquivFin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Clique trees of finite chordal graphs

Use the library’s perfect-elimination-order definition of chordality. Inserting a simplicial
vertex either enlarges the existing bag of its later neighbors or creates one leaf
bag. Conversely, pruning a tree representation finds a simplicial vertex in every
nonempty induced restriction. The bag indices in the final tree are exactly the
maximal cliques, not arbitrary bags of a tree decomposition.

The intersection-weight deficit is the sum of the extra connected components among
the vertex occurrence sets. Thus an optimum gives a clique tree precisely when the
incidence bound is attainable. The finite checker and enumeration retain all ties.
-/
namespace SimpleGraph.CliqueTree
open Finset Function
variable {V I J : Type*} [DecidableEq V] (G : SimpleGraph V)

private def Clique (C : Finset V) := G.IsClique (C : Set V)
private def SimpAt (S : Finset V) (x : V) :=
  ∀ y ∈ S, ∀ z ∈ S, G.Adj x y → G.Adj x z → y ≠ z → G.Adj y z
private def Ordered : List V → Prop
  | [] => True
  | x :: l => SimpAt G l.toFinset x ∧ Ordered l
private lemma ordered_iff (l : List V) (nd : l.Nodup) :
    Ordered G l ↔ ∀ i j k : Fin l.length, i < j → i < k → j ≠ k →
    G.Adj (l.get i) (l.get j) → G.Adj (l.get i) (l.get k) → G.Adj (l.get j) (l.get k) := by
  induction l with
  | nil => simp [Ordered]
  | cons x l ih =>
    constructor
    · rintro ⟨first, tail⟩ i j k; refine Fin.cases ?_ (fun t => ?_) i
      · intro ij ik jk
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt ij)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt ik)
        intro a b; by_cases eq : l.get j = l.get k
        · exact False.elim (jk (congrArg Fin.succ (List.nodup_iff_injective_get.mp nd.of_cons eq)))
        · exact first _ (List.mem_toFinset.mpr (l.get_mem j)) _
            (List.mem_toFinset.mpr (l.get_mem k)) a b eq
      · intro tj tk jk
        obtain ⟨j, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt tj)
        obtain ⟨k, rfl⟩ := Fin.exists_succ_eq_of_ne_zero (Fin.ne_zero_of_lt tk)
        exact (ih nd.of_cons).mp tail t j k (Fin.succ_lt_succ_iff.mp tj)
          (Fin.succ_lt_succ_iff.mp tk)
          (fun e => jk (e ▸ rfl))
    · intro h; constructor
      · intro a am b bm ea eb ne
        obtain ⟨j, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp am)
        obtain ⟨k, rfl⟩ := List.mem_iff_get.mp (List.mem_toFinset.mp bm)
        exact h 0 j.succ k.succ (Fin.succ_pos _) (Fin.succ_pos _)
          (fun e => ne (congrArg l.get (Fin.succ_injective _ e))) ea eb
      · apply (ih nd.of_cons).mpr; intro i j k ij ik jk
        exact h i.succ j.succ k.succ (Fin.succ_lt_succ_iff.mpr ij) (Fin.succ_lt_succ_iff.mpr ik)
          (fun e => jk (Fin.succ_injective _ e))
private lemma list_iff [Fintype V] :
    G.IsChordal ↔ ∃ l : List V, l.Nodup ∧ l.toFinset = univ ∧ Ordered G l := by
  rw [isChordal_iff_exists_perfectEliminationOrder]; constructor
  · rintro ⟨n, e, h⟩; let l := List.ofFn e; have nd : l.Nodup := List.nodup_ofFn.mpr e.injective
    refine ⟨l, nd, ?_, ?_⟩
    · ext x; simp [l, List.mem_ofFn, e.surjective x]
    · rw [ordered_iff G l nd]; intro i j k ij ik jk
      let ix (t : Fin l.length) : Fin n := ⟨t.val, by simpa [l] using t.isLt⟩
      have jn : ix j ≠ ix k := fun eq => jk (Fin.ext (congrArg (fun z : Fin n => z.val) eq))
      simpa [l, ix] using (isPerfectEliminationOrder_iff.mp h (i := ix i) (j := ix j)
        (k := ix k) ij ik jn)
  · rintro ⟨l, nd, all, h⟩; have cover (v : V) : v ∈ l := List.mem_toFinset.mp (all ▸ mem_univ v)
    refine ⟨l.length, nd.getEquivOfForallMemList l cover, isPerfectEliminationOrder_iff.mpr ?_⟩
    exact (ordered_iff G l nd).mp h

/-- **The maximal cliques of the graph.** The elements are the inclusion-maximal
cliques, not just the cliques of largest cardinality. They index every candidate tree.

Source: D. Mayhew and A. Probert, [*Reduced clique graphs: a correction to “Chordal graphs and their clique graphs”*, pp. 1–2](https://arxiv.org/pdf/2301.03781v4#page=2). -/
@[expose] public def bags [Fintype V] [DecidableRel G.Adj] : Finset (Finset V) :=
  univ.filter fun K => decide ((∀ u ∈ K, ∀ v ∈ K, u ≠ v → G.Adj u v) ∧
    ∀ x : V, x ∉ K → ¬ ∀ v ∈ K, G.Adj x v)

/-- **Membership agrees with library maximality.** The finite bag enumeration
has exactly the sets maximal for `SimpleGraph.IsClique`.

Source: Mayhew–Probert, [pp. 1–2](https://arxiv.org/pdf/2301.03781v4#page=2), vertex set of the clique graph. -/
public theorem mem_bags [Fintype V] [DecidableRel G.Adj] {K : Finset V} :
    K ∈ bags G ↔ Maximal G.IsClique (K : Set V) := by
  simp only [bags, mem_filter, mem_univ, true_and, decide_eq_true_eq, isMaximalClique_iff]
  constructor
  · rintro ⟨cl, no⟩; refine ⟨cl, ?_⟩; intro T all sub x xm; by_contra out
    exact no x out (fun y ym => all xm (sub ym) (fun eq => out (eq ▸ ym)))
  · rintro ⟨cl, maxi⟩; refine ⟨cl, ?_⟩; intro x out adj
    have larger : G.IsClique (insert x (K : Set V)) := by
      intro u um v vm ne; rcases um with rfl | um <;> rcases vm with rfl | vm
      · contradiction
      · exact adj _ vm
      · exact (adj _ um).symm
      · exact cl um vm ne
    exact out (maxi _ larger (Set.subset_insert ..) (Set.mem_insert ..))

private def Fiber (b : I → Finset V) (v : V) := {i | v ∈ b i}
private def Running (T : SimpleGraph I) (b : I → Finset V) :=
  ∀ v, (T.induce (Fiber b v)).Preconnected
private def Family (G : SimpleGraph V) (S : Finset V) (b : I → Finset V) :=
  (∀ i, b i ⊆ S ∧ Clique G (b i)) ∧
  (∀ K ⊆ S, Clique G K → ∃ i, K ⊆ b i) ∧ (∀ i j, b i ⊆ b j → i = j)

/-- **Running intersection on the actual maximal cliques.** A clique tree is a
Mathlib tree on these bags. For each graph vertex its containing bags induce a connected
subgraph of the tree. An empty intersection is allowed between unrelated bags.

Source: Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2), the definition of a clique tree. -/
public def IsCliqueTree [Fintype V] [DecidableRel G.Adj] (T : SimpleGraph ↥(bags G)) :=
  T.IsTree ∧ ∀ v, (T.induce {i | v ∈ i.val}).Connected

private def grow (T : SimpleGraph I) (j : I) : SimpleGraph (Option I) where
  Adj a b := match a, b with
    | some x, some y => T.Adj x y
    | none, some y => j = y
    | some x, none => j = x
    | none, none => False
  symm := ⟨by intro a b h; cases a <;> cases b <;> first | exact h | exact T.symm.symm _ _ h⟩
  loopless := ⟨by intro a; cases a <;> first | exact id | exact T.loopless.irrefl _⟩
private def oldHom (T : SimpleGraph I) (j : I) : T →g grow T j := ⟨some, fun e => e⟩
private lemma grow_tree [Finite I] (T : SimpleGraph I) (j : I) (tr : T.IsTree) :
    (grow T j).IsTree := by
  classical
  let _ := Fintype.ofFinite I
  let H := grow T j
  have reach (x : Option I) : H.Reachable (some j) x := by
    cases x with
    | none => exact (show H.Adj (some j) none from rfl).reachable
    | some i => exact (tr.connected j i).map (oldHom T j)
  have con := H.connected_iff_exists_forall_reachable.mpr ⟨some j, reach⟩
  let f : Sym2 I → Sym2 (Option I) := Sym2.map some
  have eq : H.edgeFinset = insert s(none, some j) (T.edgeFinset.image f) := by
    ext z; induction z using Sym2.inductionOn with | _ a b =>
      rw [mem_insert, mem_image, H.mem_edgeFinset]; change H.Adj a b ↔ _
      constructor
      · cases a <;> cases b
        · intro h; exact h.elim
        · rename_i y; intro h
          exact Or.inl (congrArg (Sym2.mk none ∘ some) (show j = y from h).symm)
        · intro h; exact Or.inl (by rw [show j = _ from h, Sym2.eq_swap])
        · rename_i x y; intro h; exact Or.inr ⟨s(x, y), T.mem_edgeFinset.mpr h, rfl⟩
      · rintro (h | ⟨z, m, h⟩)
        · rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
        · induction z using Sym2.inductionOn with | _ u v =>
            rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact T.mem_edgeFinset.mp m
            · exact (show T.Adj u v from T.mem_edgeFinset.mp m).symm
  have out : s(none, some j) ∉ T.edgeFinset.image f := by
    rintro m; obtain ⟨z, _, h⟩ := mem_image.mp m
    induction z using Sym2.inductionOn with | _ u v =>
      rcases Sym2.eq_iff.mp h with ⟨h, _⟩ | ⟨_, h⟩ <;> contradiction
  apply isTree_iff_connected_and_card.mpr; refine ⟨con, ?_⟩
  have inj : Injective f := Sym2.map.injective (Option.some_injective I)
  rw [Nat.card_eq_fintype_card, ← edgeFinset_card, eq, card_insert_of_notMem out,
    card_image_of_injective _ inj, tr.card_edgeFinset, Nat.card_eq_fintype_card,
    Fintype.card_option]

private def more (b : I → Finset V) (K : Finset V) : Option I → Finset V
  | none => K
  | some i => b i
omit [DecidableEq V] in
private lemma grow_run {T : SimpleGraph I} {b : I → Finset V} (run : Running T b)
    (j : I) (K : Finset V)
    (glue : ∀ v ∈ K, ∀ i, v ∈ b i → v ∈ b j) : Running (grow T j) (more b K) := by
  intro v; let H := (grow T j).induce (Fiber (more b K) v)
  let h : T.induce (Fiber b v) →g H := ⟨fun x => ⟨some x.val, x.prop⟩, fun e => e⟩
  have old (i k : I) (vi : v ∈ b i) (vk : v ∈ b k) : H.Reachable ⟨some i, vi⟩ ⟨some k, vk⟩ :=
    (run v ⟨i, vi⟩ ⟨k, vk⟩).map h
  have leaf (vk : v ∈ K) (i : I) (vi : v ∈ b i) : H.Reachable ⟨none, vk⟩ ⟨some i, vi⟩ := by
    have vj := glue v vk i vi
    exact (show H.Adj ⟨none, vk⟩ ⟨some j, vj⟩ from rfl).reachable.trans (old j i vj vi)
  rintro ⟨i, wi⟩ ⟨k, wk⟩; cases i <;> cases k
  · exact .refl _
  · exact leaf wi _ wk
  · exact (leaf wk _ wi).symm
  · exact old _ _ wi wk

private def Witness (G : SimpleGraph V) (S : Finset V) :=
  ∃ (I : Type) (_ : Fintype I) (T : SimpleGraph I) (b : I → Finset V),
    T.IsTree ∧ Running T b ∧ Family G S b
-- Insert the vertices in reverse elimination order. If the later neighborhood was
-- already a maximal bag, enlarge it in place; otherwise attach a leaf to a bag
-- containing that neighborhood. In either case the bags stay maximal and distinct.
private lemma witness_ordered (l : List V) (nd : l.Nodup) (ord : Ordered G l) :
    Witness G l.toFinset := by
  classical
  induction l with
  | nil =>
    refine ⟨Unit, inferInstance, ⊥, fun _ => ∅, ?_, ?_, ?_⟩
    · exact ⟨⟨fun a b => Subsingleton.elim a b ▸ .refl _⟩, isAcyclic_bot⟩
    · intro v a; exact (notMem_empty v a.prop).elim
    · exact ⟨fun _ => ⟨Subset.rfl, by simp [Clique]⟩, fun _ sub _ => ⟨(), sub⟩,
      fun i j _ => Subsingleton.elim _ _⟩
  | cons x l ih =>
    obtain ⟨I, fi, T, b, tr, run, valid, cofinal, antichain⟩ := ih nd.of_cons ord.2
    let S := l.toFinset; let N := S.filter (G.Adj x); let K := insert x N
    have xs : x ∉ S := fun m => nd.notMem (List.mem_toFinset.mp m)
    have ns : N ⊆ S := filter_subset ..
    have nc : Clique G N := by
      intro a am b bm ne
      exact ord.1 a (ns am) b (ns bm) (mem_filter.mp am).2 (mem_filter.mp bm).2 ne
    have kc : Clique G K := by
      intro a am c cm ne
      rcases mem_insert.mp am with rfl | am <;> rcases mem_insert.mp cm with rfl | cm
      · contradiction
      · exact (mem_filter.mp cm).2
      · exact (mem_filter.mp am).2.symm
      · exact nc am cm ne
    have ks : K ⊆ insert x S := insert_subset_insert _ ns
    have fresh (i) : x ∉ b i := fun m => xs ((valid i).1 m)
    have casesQ (Q : Finset V) (sub : Q ⊆ insert x S) (cl : Clique G Q) : Q ⊆ K ∨ ∃ i, Q ⊆ b i := by
      by_cases xm : x ∈ Q
      · left; intro u um; by_cases eq : u = x; · exact mem_insert.mpr (Or.inl eq)
        exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_insert.mp (sub um)).resolve_left eq,
          cl xm um (Ne.symm eq)⟩)
      · right; apply cofinal Q _ cl; intro u um
        exact (mem_insert.mp (sub um)).resolve_left (fun e => xm (e ▸ um))
    obtain ⟨j, parent⟩ := cofinal N ns nc
    have xk : x ∈ K := mem_insert_self ..
    rw [List.toFinset_cons]; change Witness G (insert x S)
    by_cases same : N = b j
    · let B i := if i = j then K else b i
      have old (i) : b i ⊆ B i := by
        by_cases eq : i = j
        · subst i; simp [B, K, ← same]
        · simp [B, eq]
      have only {v i} (ne : v ≠ x) : v ∈ B i ↔ v ∈ b i := by
        by_cases eq : i = j <;> simp [B, eq, K, ne, same]
      refine ⟨I, fi, T, B, tr, ?_, ?_, ?_, ?_⟩
      · intro v; by_cases eq : v = x
        · subst v; intro u w; suffices h : u = w from h ▸ .refl _
          have one (k : Fiber B x) : k.val = j := by
            by_contra no; have m : x ∈ B k.val := k.prop; simp [B, no, fresh] at m
          exact Subtype.ext ((one u).trans (one w).symm)
        · have e : Fiber B v = Fiber b v := Set.ext (fun _ => only eq); rw [e]; exact run v
      · intro i; by_cases eq : i = j
        · simpa [B, eq] using (show K ⊆ insert x S ∧ Clique G K from ⟨ks, kc⟩)
        · have sub := (valid i).1.trans (subset_insert x S)
          simpa [B, eq] using (show b i ⊆ insert x S ∧ Clique G (b i) from ⟨sub, (valid i).2⟩)
      · intro Q sub cl; rcases casesQ Q sub cl with h | ⟨i, h⟩; · exact ⟨j, by simpa [B] using h⟩
        exact ⟨i, h.trans (old i)⟩
      · intro i k sub; apply antichain; intro v m
        exact (only (fun eq => fresh i (eq ▸ m))).mp (sub (old i m))
    · refine ⟨Option I, inferInstance, grow T j, more b K, grow_tree T j tr,
        grow_run run j K ?_, ?_, ?_, ?_⟩
      · intro v vk i vm
        exact parent ((mem_insert.mp vk).resolve_left (fun eq => fresh i (eq ▸ vm)))
      · intro i; cases i with
        | none => exact ⟨ks, kc⟩
        | some i => exact ⟨(valid i).1.trans (subset_insert ..), (valid i).2⟩
      · intro Q sub cl; rcases casesQ Q sub cl with h | ⟨i, h⟩; · exact ⟨none, h⟩
        exact ⟨some i, h⟩
      · intro i k sub; cases i with
        | none => cases k with
          | none => rfl
          | some k => exact (fresh k (sub xk)).elim
        | some i => cases k with
          | some k => exact congrArg some (antichain i k sub)
          | none =>
            have intoN : b i ⊆ N :=
              fun u m => (mem_insert.mp (sub m)).resolve_left (fun e => fresh i (e ▸ m))
            have eq := antichain i j (intoN.trans parent); subst i
            exact (same (Subset.antisymm parent intoN)).elim

private lemma full_family [Fintype V] [DecidableRel G.Adj] :
    Family G univ (fun i : bags G => i.val) := by
  classical
  have extC (K : Finset V) (cl : Clique G K) : ∃ i : bags G, K ⊆ i.val := by
    let P := univ.filter fun D : Finset V => K ⊆ D ∧ Clique G D
    obtain ⟨D, m, maxi⟩ := P.exists_max_image card ⟨K, mem_filter.mpr ⟨mem_univ _, Subset.rfl, cl⟩⟩
    obtain ⟨sub, dc⟩ := (mem_filter.mp m).2
    refine ⟨⟨D, (mem_bags G).mpr (isMaximalClique_iff.mpr ⟨dc, ?_⟩)⟩, sub⟩
    intro A ac da; have subA : K ⊆ A.toFinset := fun u um => Set.mem_toFinset.mpr (da (sub um))
    have p : A.toFinset ∈ P := mem_filter.mpr ⟨mem_univ _, subA, by simpa [Clique] using ac⟩
    have dsub : D ⊆ A.toFinset := fun _ m => Set.mem_toFinset.mpr (da m)
    have eq := eq_of_subset_of_card_le dsub (maxi _ p)
    intro u um; exact eq ▸ Set.mem_toFinset.mpr um
  refine ⟨fun i => ⟨subset_univ _, ((mem_bags G).mp i.prop).prop⟩, fun K _ => extC K, ?_⟩
  intro i j sub
  apply Subtype.ext; apply Finset.coe_injective
  exact ((mem_bags G).mp i.prop).eq_of_le ((mem_bags G).mp j.prop).prop sub
private lemma nonempty_fiber [Fintype V] [DecidableRel G.Adj] (v : V) :
    Nonempty (Fiber (fun i : bags G => i.val) v) := by
  obtain ⟨j, sub⟩ := (full_family G).2.1 {v} (subset_univ _) (by simp [Clique])
  exact ⟨⟨j, sub (mem_singleton_self v)⟩⟩
private lemma clique_of_witness [Fintype V] [DecidableRel G.Adj] (existsT : Witness G univ) :
    ∃ T, IsCliqueTree G T := by
  classical
  obtain ⟨I, fi, T, b, tr, run, valid, cover, anti⟩ := existsT
  let f (i : I) : bags G := ⟨b i, (mem_bags G).mpr (isMaximalClique_iff.mpr ⟨(valid i).2, by
    intro A cl sub; obtain ⟨j, hj⟩ := cover A.toFinset (subset_univ _) (by simpa [Clique] using cl)
    have e := anti i j (fun v m => hj (Set.mem_toFinset.mpr (sub m)))
    subst j; exact fun v m => hj (Set.mem_toFinset.mpr m)⟩)⟩
  have inj : Injective f := fun i j h => anti i j ((congrArg Subtype.val h : b i = b j).le)
  have onto : Surjective f := by
    intro K; obtain ⟨i, h⟩ := cover K.val (subset_univ _) ((mem_bags G).mp K.prop).prop
    exact ⟨i, Subtype.ext (Subset.antisymm ((isMaximalClique_iff.mp ((mem_bags G).mp K.prop)).2
      _ (valid i).2 h) h)⟩
  let e := Equiv.ofBijective f ⟨inj, onto⟩
  let H := T.comap e.symm
  let iso : T ≃g H := ⟨e, by intro i j; change T.Adj (e.symm (e i)) (e.symm (e j)) ↔ _; simp⟩
  refine ⟨H, iso.isTree_iff.mp tr, fun v => ?_⟩
  let _ : Nonempty {K : bags G // v ∈ K.val} := nonempty_fiber G v
  have pre := run v
  let g : T.induce (Fiber b v) →g H.induce {K | v ∈ K.val} :=
    ⟨fun i => ⟨f i.val, i.prop⟩, fun m => iso.toHom.map_rel m⟩
  have sur : Surjective g := by rintro ⟨k, m⟩; obtain ⟨i, rfl⟩ := onto k; exact ⟨⟨i, m⟩, rfl⟩
  exact ⟨pre.map g sur⟩

-- The labels need not be maximal during leaf pruning. Co-occurrence is required
-- only on the currently active original vertices.
private def Represents (S : Finset V) (b : I → Finset V) :=
  (∀ x ∈ S, ∃ i, x ∈ b i) ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → (G.Adj x y ↔ ∃ i, x ∈ b i ∧ y ∈ b i)
private lemma map_reach {T : SimpleGraph I} {H : SimpleGraph J} (f : I → J)
    (step : ∀ i j, T.Adj i j → H.Reachable (f i) (f j)) {i j} (r : T.Reachable i j) :
    H.Reachable (f i) (f j) := by
  obtain ⟨p⟩ := r; induction p with
  | nil => exact .refl _
  | cons a p ih => exact (step _ _ a).trans ih

omit [DecidableEq V] in
-- If a leaf has a private active vertex, all its neighbors lie in that leaf bag.
-- Otherwise fold the leaf into its neighbor; the occurrence subtrees remain connected.
private lemma simplicial_aux (S : Finset V) (non : S.Nonempty) (n : ℕ) : ∀ {I : Type*} [Fintype I]
      (T : SimpleGraph I) (b : I → Finset V),
    Fintype.card I ≤ n → T.IsTree → (∀ v ∈ S, (T.induce (Fiber b v)).Preconnected) →
        Represents G S b → ∃ x ∈ S, SimpAt G S x := by
  classical
  induction n using Nat.strong_induction_on with | ind n ih =>
    intro I fi T b bound tr running rep
    rcases subsingleton_or_nontrivial I with single | nontriv
    · obtain ⟨x, xm⟩ := non; refine ⟨x, xm, ?_⟩; intro y ym z zm _ _ ne
      obtain ⟨i, yi⟩ := rep.1 y ym; obtain ⟨j, zj⟩ := rep.1 z zm
      exact (rep.2 y ym z zm ne).mpr ⟨i, yi, Subsingleton.elim i j ▸ zj⟩
    · let _ : Nontrivial I := nontriv
      obtain ⟨leaf, deg⟩ := tr.exists_vert_degree_one_of_nontrivial
      obtain ⟨j, adj, unique⟩ := degree_eq_one_iff_existsUnique_adj.mp deg
      by_cases privateV : ∃ x ∈ S, x ∈ b leaf ∧ x ∉ b j
      · obtain ⟨x, xm, xl, xj⟩ := privateV
        have only (i : I) (xi : x ∈ b i) : i = leaf := by
          obtain ⟨p⟩ := running x xm ⟨leaf, xl⟩ ⟨i, xi⟩
          by_contra ne
          have pnon : ¬p.Nil := fun h => ne (congrArg Subtype.val h.eq).symm
          have e : T.Adj leaf p.snd.val := p.adj_snd pnon
          exact xj ((unique _ e) ▸ p.snd.prop)
        refine ⟨x, xm, ?_⟩; intro y ym z zm xy xz ne
        obtain ⟨i, xi, yi⟩ := (rep.2 x xm y ym xy.ne).mp xy
        obtain ⟨k, xk, zk⟩ := (rep.2 x xm z zm xz.ne).mp xz
        exact (rep.2 y ym z zm ne).mpr ⟨leaf, only i xi ▸ yi, only k xk ▸ zk⟩
      · let L := {l : I // l ≠ leaf}; let H : SimpleGraph L := T.induce {leaf}ᶜ
        let parent : L := ⟨j, adj.ne.symm⟩
        let drop (i : I) : L := if h : i = leaf then parent else ⟨i, h⟩
        have keep (i : L) : drop i.val = i := by simp [drop, i.prop]
        have dl : drop leaf = parent := by simp [drop]
        have step (i k : I) (e : T.Adj i k) : drop i = drop k ∨ H.Adj (drop i) (drop k) := by
          by_cases il : i = leaf
          · subst i; have eq := unique k e; subst k; left; simp [drop, parent, adj.ne.symm]
          by_cases kl : k = leaf
          · subst k; have eq := unique i e.symm; subst i; left; simp [drop, parent, adj.ne.symm]
          · right; change T.Adj (drop i).val (drop k).val; simpa [drop, il, kl] using e
        have preserves (v : V) (m : v ∈ S) (i : I) (vi : v ∈ b i) : v ∈ b (drop i).val := by
          by_cases il : i = leaf
          · subst i; rw [dl]; by_contra nope; exact privateV ⟨v, m, vi, nope⟩
          · simpa [drop, il] using vi
        let B (i : L) := b i.val
        have rr : Represents G S B := by
          refine ⟨fun x m => ?_, ?_⟩
          · obtain ⟨i, k⟩ := rep.1 x m; exact ⟨drop i, preserves x m i k⟩
          · intro x xm y ym ne; rw [rep.2 x xm y ym ne]; constructor
            · rintro ⟨i, h, k⟩; exact ⟨drop i, preserves x xm i h, preserves y ym i k⟩
            · rintro ⟨i, h, k⟩; exact ⟨i.val, h, k⟩
        have run (v : V) (m : v ∈ S) : (H.induce (Fiber B v)).Preconnected := by
          let F (x : Fiber b v) : Fiber B v := ⟨drop x.val, preserves v m _ x.prop⟩
          intro x y; have reach := running v m ⟨x.val.val, x.prop⟩ ⟨y.val.val, y.prop⟩
          have eq (z : Fiber B v) : F ⟨z.val.val, z.prop⟩=z := Subtype.ext (keep z.val)
          rw [← eq x, ← eq y]; apply map_reach F _ reach
          intro i k e; rcases step i.val k.val e with same | edge
          · exact (Subtype.ext same : F i = F k) ▸ SimpleGraph.Reachable.refl _
          · exact (show (H.induce (Fiber B v)).Adj (F i) (F k) from edge).reachable
        have tree : H.IsTree := ⟨tr.connected.induce_compl_singleton_of_degree_eq_one deg,
          tr.isAcyclic.induce _⟩
        have size : Fintype.card L < Fintype.card I := by
          apply Fintype.card_lt_of_injective_not_surjective (f := Subtype.val) Subtype.val_injective
          intro all; obtain ⟨i, eq⟩ := all leaf; exact i.prop eq
        exact ih _ (size.trans_le bound) H B le_rfl tree run rr

private lemma order_of_tree [Finite I] {T : SimpleGraph I} {b : I → Finset V} (tr : T.IsTree)
    (run : Running T b)
    (S : Finset V) (rep : Represents G S b) :
    ∃ l : List V, l.Nodup ∧ l.toFinset = S ∧ Ordered G l := by
  classical
  let _ := Fintype.ofFinite I
  induction S using Finset.strongInductionOn with | _ S ih =>
    rcases S.eq_empty_or_nonempty with eq | non; · subst S; exact ⟨[], by simp, by simp, trivial⟩
    obtain ⟨x, xm, simpV⟩ := simplicial_aux G S non (Fintype.card I) T b le_rfl tr
      (fun v _ => run v) rep
    have sub := erase_subset x S
    obtain ⟨l, nd, eq, ord⟩ := ih _ (erase_ssubset xm)
      ⟨fun y m => rep.1 y (sub m), fun y m z k => rep.2 y (sub m) z (sub k)⟩
    have fresh : x ∉ l := fun m => notMem_erase x S (eq ▸ List.mem_toFinset.mpr m)
    refine ⟨x :: l, List.nodup_cons.mpr ⟨fresh, nd⟩, by simp [eq, insert_erase xm], ?_, ord⟩
    intro y ym z zm; rw [eq] at ym zm; exact simpV y (sub ym) z (sub zm)

/-- **Clique-tree characterization of chordality.** A finite graph admits
a perfect elimination order if and only if it has a tree on all its inclusion-maximal
cliques satisfying running intersection. For disconnected graphs, edges joining different
components' bags may have empty intersection.

Source: F. Gavril, *The intersection graphs of subtrees in trees are exactly the chordal graphs* (1974) (not read; unverified); P. Buneman, *A characterisation of rigid circuit graphs* (1974) (not read; unverified); Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2). -/
public theorem chordal_iff [Fintype V] [DecidableRel G.Adj] :
    G.IsChordal ↔ ∃ T, IsCliqueTree G T := by
  rw [list_iff]; constructor
  · rintro ⟨l, nd, eq, ord⟩; exact clique_of_witness G (eq ▸ witness_ordered G l nd ord)
  · rintro ⟨T, tr, run⟩; have fam := full_family G
    apply order_of_tree G tr (fun v => (run v).preconnected) univ
    refine ⟨fun x _ => ?_, ?_⟩
    · obtain ⟨j⟩ := nonempty_fiber G x; exact ⟨j.val, j.prop⟩
    · intro x _ y _ ne; constructor
      · intro edge; have cl : Clique G {x, y} := by simpa [Clique, ne] using edge
        obtain ⟨i, h⟩ := fam.2.1 {x, y} (subset_univ _) cl; exact ⟨i, h (by simp), h (by simp)⟩
      · rintro ⟨i, h, k⟩; exact (fam.1 i).2 h k ne

variable [Fintype V] [DecidableRel G.Adj]
/-- **Intersection of an unordered pair of maximal cliques.** The weight is the
cardinality of the intersection, zero for disjoint bags. An arbitrary bag pair is not
promised to separate vertices. The separator theorem concerns edges of a clique tree.

Source: Mayhew–Probert, [pp. 1–2 and Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6); here the full graph on bags also allows zero intersections. -/
@[expose] public def separator : Sym2 ↥(bags G) → Finset V :=
  Sym2.lift ⟨fun a b => a.val ∩ b.val, fun _ _ => inter_comm ..⟩

/-- **Weight of a tree candidate.** Sum the separator sizes over its unordered
edges, counted once. No restriction is imposed here that adjacent bags intersect.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6), cardinality weighting, extended to zero intersections. -/
public noncomputable def weight (T : SimpleGraph ↥(bags G)) : ℕ := by
  classical exact ∑ e ∈ T.edgeFinset, (separator G e).card

/-- **Total size of all maximal bags.** This counts every vertex once for each
maximal clique in which it occurs.

Source: Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2), clique-tree incidence; the double-counting expression is derived here. -/
@[expose] public def mass := ∑ K ∈ bags G, K.card
private abbrev Occ (v : V) := {i : ↥(bags G) // v ∈ i.val}
private abbrev traceGraph (T : SimpleGraph ↥(bags G)) (v : V) := T.induce {i | v ∈ i.val}
private lemma mass_fibers : mass G = ∑ v : V, Nat.card (Occ G v) := by
  classical
  have count (K : bags G) : K.val.card = ∑ v : V, (if v ∈ K.val then 1 else 0 : ℕ) := by simp
  change (∑ K ∈ bags G, K.card) = _; rw [← sum_attach (bags G)]
  change (∑ K : bags G, K.val.card) = _; simp_rw [count]; rw [sum_comm]
  apply sum_congr rfl; intro v _
  rw [sum_boole, Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
private lemma weight_fibers (T : SimpleGraph ↥(bags G)) :
    weight G T = ∑ v : V, (traceGraph G T v).edgeSet.ncard := by
  classical
  have count (e) : (separator G e).card = ∑ v : V, (if v ∈ separator G e then 1 else 0 : ℕ) := by
    simp
  unfold weight; simp_rw [count]; rw [sum_comm]; apply sum_congr rfl; intro v _; rw [sum_boole]
  let H := traceGraph G T v
  let f : Sym2 (Occ G v) → Sym2 ↥(bags G) := Sym2.map Subtype.val
  have eq : H.edgeFinset.image f = T.edgeFinset.filter fun e => v ∈ separator G e := by
    ext e; rw [mem_filter, mem_image]; induction e using Sym2.inductionOn with | _ a b =>
      constructor
      · rintro ⟨w, m, ew⟩; induction w using Sym2.inductionOn with | _ x y =>
          have adj : T.Adj x.val y.val := H.mem_edgeFinset.mp m
          rcases Sym2.eq_iff.mp ew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact ⟨T.mem_edgeFinset.mpr adj, mem_inter.mpr ⟨x.prop, y.prop⟩⟩
          · exact ⟨T.mem_edgeFinset.mpr adj.symm, mem_inter.mpr ⟨y.prop, x.prop⟩⟩
      · rintro ⟨edge, m⟩; change v ∈ a.val ∩ b.val at m
        let x : Occ G v := ⟨a, (mem_inter.mp m).1⟩; let y : Occ G v := ⟨b, (mem_inter.mp m).2⟩
        exact ⟨s(x, y), H.mem_edgeFinset.mpr (show H.Adj x y from T.mem_edgeFinset.mp edge), rfl⟩
  have inj : Injective f := Sym2.map.injective Subtype.val_injective
  rw [← eq, card_image_of_injective _ inj]; exact Set.ncard_eq_toFinset_card' _ |>.symm

/-- **Exact weight deficit from disconnected vertex occurrences.** In any tree on
the maximal cliques, its total intersection weight plus the sum, over vertices, of
the numbers of components of their induced bag subgraphs equals the total bag size.
Thus every extra component costs exactly one unit of weight.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6), maximum-weight characterization; the component-count identity is derived here. -/
public theorem weight_identity (T : SimpleGraph ↥(bags G)) (tr : T.IsTree) :
    weight G T + ∑ v : V, Nat.card (T.induce {i | v ∈ i.val}).ConnectedComponent = mass G := by
  rw [weight_fibers, mass_fibers, ← sum_add_distrib]; apply sum_congr rfl; intro v _
  exact (tr.isAcyclic.induce _).ncard_edgeSet_add_card_connectedComponent
private lemma positive (T : SimpleGraph ↥(bags G)) (v : V) :
    0 < Nat.card (traceGraph G T v).ConnectedComponent := by
  obtain ⟨a⟩ := nonempty_fiber G v
  let _ : Nonempty (traceGraph G T v).ConnectedComponent :=
    ⟨(traceGraph G T v).connectedComponentMk a⟩
  exact Nat.card_pos

/-- **Upper bound with its equality condition.** A tree attains the sum of bag
sizes minus the graph's vertex count exactly when it is a clique tree. The equality
is stated additively, so natural subtraction cannot hide a failed bound.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6); this saturation criterion follows by counting each vertex's induced forest. -/
public theorem weight_bound (T : SimpleGraph ↥(bags G)) (tr : T.IsTree) :
    weight G T + Fintype.card V ≤ mass G ∧
      (weight G T + Fintype.card V = mass G ↔ IsCliqueTree G T) := by
  let c (v : V) := Nat.card (traceGraph G T v).ConnectedComponent
  have eq := weight_identity G T tr; change weight G T + ∑ v, c v = mass G at eq
  have le (v : V) : 1 ≤ c v := positive G T v
  have all := sum_le_sum (s := univ) (fun v _ => le v)
  simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] at all
  refine ⟨by omega, ⟨fun sat => ⟨tr, ?_⟩, ?_⟩⟩
  · intro v; apply card_connectedComponent_eq_one_iff.mp
    by_contra ne; have lt : (1 : ℕ) < c v := by have h := le v; change c v ≠ 1 at ne; omega
    have all' := sum_lt_sum (s := univ) (fun x _ => le x) ⟨v, mem_univ v, lt⟩
    simp only [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] at all'; omega
  · rintro ⟨_, run⟩; have one (v : V) : c v = 1 := card_connectedComponent_eq_one_iff.mpr (run v)
    simpa only [one, sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.cast_id] using eq

/-- **Maximum-weight characterization of all clique trees.** For a chordal graph,
a tree on its maximal cliques satisfies running intersection if and only if its total
intersection weight is at least that of every tree on those same bags. This compares
all spanning trees of the complete graph of bags, including ties.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6), citing Blair–Peyton's Theorem 3.6. The comparison here extends the intersection graph by the zero-weight pairs. -/
public theorem maximum_iff (chordal : G.IsChordal) (T : SimpleGraph ↥(bags G)) (tr : T.IsTree) :
    IsCliqueTree G T ↔ ∀ U : SimpleGraph ↥(bags G), U.IsTree → weight G U ≤ weight G T := by
  obtain ⟨U, ok⟩ := (chordal_iff G).mp chordal
  have bound := weight_bound G T tr; have sat := (weight_bound G U ok.1).2.mpr ok
  constructor
  · intro ct H tree; have eq := bound.2.mpr ct; have le := (weight_bound G H tree).1; omega
  · intro opt; apply bound.2.mp; have high := opt U ok.1; omega

/-- **Running intersection along a clique-tree path.** Suppose the bags containing each
vertex induce a connected subtree. Then every vertex shared by the end bags lies in every
bag on their unique simple path. A spanning tree of the bags alone need not have this property.

Source: Mayhew–Probert, [§2, pp. 3–4](https://arxiv.org/pdf/2301.03781v4#page=3), equivalent clique-tree path property. -/
public theorem on_path {T : SimpleGraph ↥(bags G)} (ct : IsCliqueTree G T) {a b : bags G}
    (p : T.Walk a b) (path : p.IsPath) {k : bags G} (km : k ∈ p.support) :
    a.val ∩ b.val ⊆ k.val := by
  intro v vm; obtain ⟨av, bv⟩ := mem_inter.mp vm
  obtain ⟨q, hq⟩ := (ct.2 v).preconnected.exists_isPath (⟨a, av⟩ : Occ G v) ⟨b, bv⟩
  let f := (Embedding.induce (G := T) {i : bags G | v ∈ i.val}).toHom
  have heq : q.map f = p := (ct.1.existsUnique_path a b).unique (hq.map Subtype.val_injective) path
  have m : k ∈ (q.map f).support := heq ▸ km
  have m' : k ∈ q.support.map f := by rwa [← Walk.support_map f q]
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp m'; exact j.prop

private lemma neighboring_bag {x y : V} (xy : G.Adj x y) : ∃ k : bags G, x ∈ k.val ∧ y ∈ k.val := by
  have cl : Clique G {x, y} := by simpa [Clique, xy.ne] using xy
  obtain ⟨i, h⟩ := (full_family G).2.1 {x, y} (subset_univ _) cl
  exact ⟨i, h (by simp), h (by simp)⟩

/-- **An edge of a clique tree gives a minimal separating set.** Suppose `K,L` are
adjacent in a tree satisfying running intersection. Then any
`x ∈ K ∖ L` and `y ∈ L ∖ K` are separated by deleting `K ∩ L`. Deleting a proper
subset of that intersection never suffices: a surviving common vertex gives a
two-edge walk from `x` to `y`. The statement is about vertex deletion in the base graph.

Source: Mayhew–Probert, [§2, Proposition 2.5, pp. 5–6](https://arxiv.org/pdf/2301.03781v4#page=5), clique-tree edge separators. -/
public theorem separator_minimal {T : SimpleGraph ↥(bags G)} (ct : IsCliqueTree G T) {K L : bags G}
    (adj : T.Adj K L) {x y : V} (hx : x ∈ K.val \ L.val) (hy : y ∈ L.val \ K.val) :
    ∀ (S : Finset V) (sub : S ⊆ K.val ∩ L.val),
      (G.induce (↑S : Set V)ᶜ).Reachable
        (⟨x, fun m => (mem_sdiff.mp hx).2 (mem_inter.mp (sub m)).2⟩)
        (⟨y, fun m => (mem_sdiff.mp hy).2 (mem_inter.mp (sub m)).1⟩) ↔ S ≠ K.val ∩ L.val := by
  classical
  intro S sub; let Z := K.val ∩ L.val; let H := T.deleteEdges {s(K, L)}
  have left (v : V) (out : v ∉ Z) (i j : bags G) (vi : v ∈ i.val) (vj : v ∈ j.val) :
      H.Reachable i j := by
    let g : (traceGraph G T v) →g H := {
      toFun := Subtype.val
      map_rel' := by
        intro a b e; refine deleteEdges_adj.mpr ⟨e, ?_⟩; intro same
        have eq : s(a.val, b.val) = s(K, L) := Set.mem_singleton_iff.mp same
        rcases Sym2.eq_iff.mp eq with h | h
        · exact out (mem_inter.mpr ⟨h.1 ▸ a.prop, h.2 ▸ b.prop⟩)
        · exact out (mem_inter.mpr ⟨h.2 ▸ b.prop, h.1 ▸ a.prop⟩) }
    exact ((ct.2 v).preconnected ⟨i, vi⟩ ⟨j, vj⟩).map g
  constructor
  · rintro reach rfl
    let side (v : V) := ∃ i : bags G, v ∈ i.val ∧ H.Reachable K i
    have cross {u v : V} (ou : u ∉ Z) (ov : v ∉ Z) (e : G.Adj u v) (h : side u) : side v := by
      obtain ⟨i, ui, r⟩ := h; obtain ⟨j, uj, vj⟩ := neighboring_bag G e
      exact ⟨j, vj, r.trans (left u ou i j ui uj)⟩
    have transfer {u v : ↥((↑Z : Set V)ᶜ)} (p : (G.induce (↑Z : Set V)ᶜ).Walk u v) :
      side u.val → side v.val := by
      induction p with
      | nil => exact id
      | @cons a b w e p ih => exact fun h => ih (cross a.prop b.prop e h)
    obtain ⟨p⟩ := reach; obtain ⟨i, yi, ri⟩ := transfer p ⟨K, (mem_sdiff.mp hx).1, .refl _⟩
    have bridge : T.IsBridge s(K, L) := isAcyclic_iff_forall_isBridge.mp ct.1.isAcyclic
      (show s(K, L) ∈ T.edgeSet from adj)
    exact bridge (ri.trans (left y (fun m => (mem_sdiff.mp hy).2 (mem_inter.mp m).1)
      _ _ yi (mem_sdiff.mp hy).1))
  · intro ne; obtain ⟨v, inZ, out⟩ : ∃ v ∈ Z, v ∉ S := by
      by_contra! no; exact ne (Subset.antisymm sub no)
    have vx : x ≠ v := fun eq => (mem_sdiff.mp hx).2 (eq ▸ (mem_inter.mp inZ).2)
    have vy : v ≠ y := fun eq => (mem_sdiff.mp hy).2 (eq ▸ (mem_inter.mp inZ).1)
    have e := (full_family G).1 K |>.2 (mem_sdiff.mp hx).1 (mem_inter.mp inZ).1 vx
    have f := (full_family G).1 L |>.2 (mem_inter.mp inZ).2 (mem_sdiff.mp hy).1 vy
    exact (show (G.induce (↑S : Set V)ᶜ).Adj ⟨x, _⟩ ⟨v, out⟩ from e).reachable.trans
      (show (G.induce (↑S : Set V)ᶜ).Adj ⟨v, out⟩ ⟨y, _⟩ from f).reachable

/-- **Adjacent bags of a clique tree intersect for connected input.** In a clique tree
of a connected graph, every pair of neighboring bags has a common vertex. Connectedness of
the input alone does not make this true in an arbitrary spanning tree on the same bags.

Source: Mayhew–Probert, [§2, Proposition 2.5, pp. 5–6](https://arxiv.org/pdf/2301.03781v4#page=6); only nonemptiness of the adjacent intersection is asserted here. -/
public theorem adjacent_inter {T : SimpleGraph ↥(bags G)} (ct : IsCliqueTree G T)
    (conn : G.Connected)
    {K L : bags G} (adj : T.Adj K L) : (K.val ∩ L.val).Nonempty := by
  have notsub (i j : bags G) (ne : i ≠ j) : ¬ i.val ⊆ j.val :=
    fun h => ne ((full_family G).2.2 _ _ h)
  obtain ⟨x, hx⟩ := not_subset.mp (notsub K L adj.ne)
  obtain ⟨y, hy⟩ := not_subset.mp (notsub L K adj.ne.symm)
  have h := separator_minimal G ct adj (mem_sdiff.mpr hx) (mem_sdiff.mpr hy) ∅ (empty_subset _)
  by_contra! none; have eq : K.val ∩ L.val = ∅ := none
  apply (h.mp ?_) eq.symm
  have con : (G.induce (↑(∅ : Finset V) : Set V)ᶜ).Connected := by
    rw [coe_empty, Set.compl_empty]
    exact conn.map G.induceUnivIso.symm.toHom G.induceUnivIso.symm.surjective
  exact con _ _

/-- **Candidate graph from an edge certificate.** Vertices are the enumerated
maximal bags, and the input contains unordered pairs of bags. Diagonal pairs are
not graph edges and will be rejected by the certificate check.

Source: Mayhew–Probert, [pp. 1–2](https://arxiv.org/pdf/2301.03781v4#page=2), the tree on maximal cliques; finite edge coding is derived here. -/
@[expose] public def candidate (F : Finset (Sym2 ↥(bags G))) : SimpleGraph ↥(bags G) :=
  fromEdgeSet (F : Set _)

/-- **Evaluate the intersection sum on a certificate.** Each supplied unordered
edge is charged the size of its label exactly once. Validity as a tree is a separate
test: the intersection sum alone is not a tree certificate.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6). -/
@[expose] public def score (F : Finset (Sym2 ↥(bags G))) := ∑ e ∈ F, (separator G e).card

/-- **Reachable bags in at most the indicated number of steps.** Only the selected
edges may be used. Retaining earlier bags makes this a distance ball rather than a
set of walks of exactly the given length.

Source: Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2), connectivity of the bag tree; this bounded traversal is derived here. -/
@[expose] public def ball (F : Finset (Sym2 ↥(bags G))) (i : bags G) : ℕ → Finset ↥(bags G)
  | 0 => {i}
  | n + 1 =>
    let B := ball F i n
    B ∪ univ.filter fun j => ∃ k ∈ B, k ≠ j ∧ s(k, j) ∈ F
private lemma ball_spec (F : Finset (Sym2 ↥(bags G))) (i : bags G) (n : ℕ) (j : bags G) :
    j ∈ ball G F i n ↔ ∃ p : (candidate G F).Walk j i, p.length ≤ n := by
  induction n generalizing j with
  | zero => simp only [ball, mem_singleton]; constructor
            · rintro rfl; exact ⟨.nil, by simp⟩
            · rintro ⟨p, h⟩; exact p.eq_of_length_eq_zero (by omega)
  | succ n ih =>
    simp only [ball, mem_union, mem_filter, mem_univ, true_and]; constructor
    · rintro (old | ⟨k, m, ne, e⟩)
      · obtain ⟨p, h⟩ := (ih _).mp old; exact ⟨p, by omega⟩
      · obtain ⟨p, h⟩ := (ih _).mp m; have edge : (candidate G F).Adj k j := ⟨e, ne⟩
        exact ⟨p.cons edge.symm, by simp only [Walk.length_cons]; omega⟩
    · rintro ⟨p, h⟩; cases p with
      | nil => exact Or.inl ((ih _).mpr ⟨.nil, by simp⟩)
      | @cons j k _ e p => exact Or.inr ⟨k, (ih _).mpr ⟨p, by simpa using h⟩, e.ne.symm,
          (show s(k, j) ∈ F ∧ k ≠ j from e.symm).1⟩
private lemma candidate_edges {F : Finset (Sym2 ↥(bags G))} (valid : ∀ e ∈ F, ¬e.IsDiag) :
    (candidate G F).edgeSet = (F : Set _) := by
  ext e; induction e using Sym2.inductionOn with | _ i j =>
    rw [mem_edgeSet, candidate, fromEdgeSet_adj]
    exact ⟨And.left, fun m => ⟨m, fun eq => valid _ m (Sym2.mk_isDiag_iff.mpr eq)⟩⟩
private lemma bag_nonempty : Nonempty ↥(bags G) := by
  obtain ⟨i, _⟩ := (full_family G).2.1 ∅ (empty_subset _) (by simp [Clique]); exact ⟨i⟩

/-- **Check the tree, independently of running intersection.** Reject loops,
require one fewer edge than vertices, and check reachability within the bag count.
Thus a disconnected object cannot pass merely by having the right number of edges.

Source: Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2); the finite tree validator is derived here. -/
@[expose] public def treeCheck (F : Finset (Sym2 ↥(bags G))) := decide
  ((∀ e ∈ F, ¬e.IsDiag) ∧ F.card + 1 = (bags G).card ∧ ∀ i j, j ∈ ball G F i (bags G).card)
private lemma tree_check_iff (F : Finset (Sym2 ↥(bags G))) : treeCheck G F = true ↔
    (∀ e ∈ F, ¬e.IsDiag) ∧ (candidate G F).IsTree := by
  classical
  have cnt (ok : ∀ e ∈ F, ¬e.IsDiag) : Nat.card (candidate G F).edgeSet = F.card := by
    rw [candidate_edges G ok]; simp
  rw [treeCheck, decide_eq_true_eq, isTree_iff_connected_and_card]; constructor
  · rintro ⟨ok, size, reach⟩; let _ := bag_nonempty G
    refine ⟨ok, ⟨fun i j => ?_⟩,
      by rw [cnt ok, Nat.card_eq_fintype_card, Fintype.card_coe]; exact size⟩
    obtain ⟨p, _⟩ := (ball_spec G F j _ i).mp (reach j i); exact p.reachable
  · rintro ⟨ok, con, size⟩; rw [cnt ok, Nat.card_eq_fintype_card, Fintype.card_coe] at size
    refine ⟨ok, size, fun i j => ?_⟩; obtain ⟨p, path⟩ := con.preconnected.exists_isPath j i
    exact (ball_spec G F i _ j).mpr ⟨p, by simpa only [Fintype.card_coe] using path.length_lt.le⟩
private lemma score_eq {F : Finset (Sym2 ↥(bags G))} (ok : ∀ e ∈ F, ¬e.IsDiag) :
    score G F = weight G (candidate G F) := by
  classical
  have eq : (candidate G F).edgeFinset = F := by
    apply Finset.coe_injective; rw [coe_edgeFinset, candidate_edges G ok]
  simp [weight, score, eq]

/-- **Verify a clique-tree certificate.** After validating the tree, one exact
integer equality tests all running-intersection conditions at once. A nonchordal
graph cannot produce a passing certificate even if a tree maximizes the weight.

Source: Mayhew–Probert, [p. 2 and Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); the exact saturation check is derived here. -/
@[expose] public def check (F : Finset (Sym2 ↥(bags G))) :=
  treeCheck G F && decide (score G F + Fintype.card V = mass G)

/-- **Correctness of the clique-tree validator.** Acceptance is equivalent to
having no malformed loop entries and giving a clique tree on the actual maximal cliques.
No promise that the input graph is chordal is required.

Source: Mayhew–Probert, [p. 2 and Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); correctness of the executable test is derived here. -/
public theorem check_iff (F : Finset (Sym2 ↥(bags G))) : check G F = true ↔
    (∀ e ∈ F, ¬e.IsDiag) ∧ IsCliqueTree G (candidate G F) := by
  rw [check, Bool.and_eq_true, tree_check_iff, decide_eq_true_eq]; constructor
  · rintro ⟨⟨ok, tr⟩, eq⟩; rw [score_eq G ok] at eq; exact ⟨ok, (weight_bound G _ tr).2.mp eq⟩
  · rintro ⟨ok, h⟩; exact ⟨⟨ok, h.1⟩, by rw [score_eq G ok]; exact (weight_bound G _ h.1).2.mpr h⟩

/-- **Enumerate every clique tree.** Enumerate subsets of the complete bag graph's
nondiagonal pairs and keep exactly the valid certificates. This exhaustive reference
implementation preserves ties and makes no polynomial running-time claim.

Source: Mayhew–Probert, [Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); the finite enumeration is derived here. -/
@[expose] public def solutions :=
  ((univ : Finset (Sym2 ↥(bags G))).filter fun e => ¬e.IsDiag).powerset.filter (fun F => check G F)

/-- **Exact chordality recognition.** The list of clique trees is nonempty exactly
when the graph has a library perfect elimination order. It includes the singleton tree
on the empty clique for the empty graph under Mathlib's maximality convention.

Source: Mayhew–Probert, [p. 2](https://arxiv.org/pdf/2301.03781v4#page=2), Gavril's characterization; completeness of the finite search is derived here. -/
public theorem solutions_iff : (solutions G).Nonempty ↔ G.IsChordal := by
  rw [chordal_iff]; constructor
  · rintro ⟨F, m⟩; exact ⟨_, ((check_iff G F).mp (mem_filter.mp m).2).2⟩
  · rintro ⟨T, ct⟩; classical
    let F := T.edgeFinset
    have valid (e) (m : e ∈ F) : ¬e.IsDiag := T.not_isDiag_of_mem_edgeSet (T.mem_edgeFinset.mp m)
    have eq : candidate G F = T := by
      ext i j; rw [candidate, fromEdgeSet_adj]
      exact ⟨fun h => T.mem_edgeFinset.mp h.1, fun e => ⟨T.mem_edgeFinset.mpr e, e.ne⟩⟩
    exact ⟨F, mem_filter.mpr ⟨mem_powerset.mpr (fun e m => mem_filter.mpr ⟨mem_univ _, valid e m⟩),
      (check_iff G F).mpr ⟨valid, eq ▸ ct⟩⟩⟩

/-- **The ordinary clique-intersection graph.** Two distinct maximal cliques are
adjacent precisely if they meet. This is not the *reduced* clique graph, in which
adjacency also imposes a separating-pair condition.

Source: Mayhew–Probert, [§1, pp. 1–2](https://arxiv.org/pdf/2301.03781v4#page=1), distinguishing the clique graph from the reduced clique graph. -/
@[expose] public def intersectionGraph : SimpleGraph ↥(bags G) where
  Adj i j := i ≠ j ∧ (i.val ∩ j.val).Nonempty
  symm := ⟨fun i j h => ⟨h.1.symm, inter_comm i.val j.val ▸ h.2⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- **The usual maximum-weight theorem on the intersection graph.** For connected
chordal input, the clique trees are exactly the maximum-weight spanning trees of the
graph of nonempty bag intersections. Unlike the complete-graph version, competitors
here may not contain zero-weight edges.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6), for the ordinary clique graph with cardinality weights. -/
public theorem maximum_intersection_iff (con : G.Connected) (chordal : G.IsChordal)
    (T : SimpleGraph ↥(bags G)) (tr : T.IsTree) : IsCliqueTree G T ↔
      T ≤ intersectionGraph G ∧ ∀ U : SimpleGraph ↥(bags G), U ≤ intersectionGraph G →
        U.IsTree → weight G U ≤ weight G T := by
  have incl {U : SimpleGraph ↥(bags G)} (ok : IsCliqueTree G U) : U ≤ intersectionGraph G :=
    fun _ _ edge => ⟨edge.ne, adjacent_inter G ok con edge⟩
  constructor
  · intro h; exact ⟨incl h, fun U _ tree => (maximum_iff G chordal T tr).mp h U tree⟩
  · rintro ⟨_, maxi⟩; obtain ⟨U, ok⟩ := (chordal_iff G).mp chordal
    have bound := weight_bound G T tr; have sat := (weight_bound G U ok.1).2.mpr ok
    have le := maxi U (incl ok) ok.1; apply bound.2.mp; omega

/-- **Every and only clique-tree certificate is enumerated.** This is a statement
about each labeled tree rather than just the existence of some solution. Two different
maximum-weight trees are not identified by their shared score.

Source: Mayhew–Probert, [Lemma 2.7, pp. 6–7](https://arxiv.org/pdf/2301.03781v4#page=6); completeness of the enumeration is derived here. -/
public theorem mem_solutions (F : Finset (Sym2 ↥(bags G))) : F ∈ solutions G ↔
    (∀ e ∈ F, ¬e.IsDiag) ∧ IsCliqueTree G (candidate G F) := by
  constructor
  · exact fun m => (check_iff G _).mp (mem_filter.mp m).2
  · intro h
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun e m => mem_filter.mpr ⟨mem_univ _, h.1 e m⟩),
      (check_iff G _).mpr h⟩

/-- **All spanning-tree candidates before the chordality check.** These labeled
trees live on the complete graph of maximal bags. They exist even when no candidate
satisfies running intersection.

Source: Mayhew–Probert, [Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); the complete graph adds zero-weight disjoint pairs and the enumeration is derived here. -/
@[expose] public def trees :=
  ((univ : Finset (Sym2 ↥(bags G))).filter fun e => ¬e.IsDiag).powerset.filter
    (fun F => treeCheck G F)

/-- **The best attainable intersection weight.** Compute the maximum over all
well-formed spanning trees of the complete bag graph. Nonchordal graphs still have a
maximum, but its score falls short of the incidence bound.

Source: Mayhew–Probert, [Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); the finite optimization value is derived here. -/
@[expose] public def bestScore := (trees G).sup (score G)
private lemma in_trees {F : Finset (Sym2 ↥(bags G))} :
    F ∈ trees G ↔ (∀ e ∈ F, ¬e.IsDiag) ∧ (candidate G F).IsTree := by
  constructor
  · exact fun h => (tree_check_iff G _).mp (mem_filter.mp h).2
  · intro h
    exact mem_filter.mpr ⟨mem_powerset.mpr (fun e m => mem_filter.mpr ⟨mem_univ _, h.1 e m⟩),
      (tree_check_iff G _).mpr h⟩
private lemma code_tree {T : SimpleGraph ↥(bags G)} [DecidableRel T.Adj] (tr : T.IsTree) :
    candidate G T.edgeFinset = T ∧ T.edgeFinset ∈ trees G := by
  have eq : candidate G T.edgeFinset = T := by
    ext i j; rw [candidate, fromEdgeSet_adj]
    exact ⟨fun h => T.mem_edgeFinset.mp h.1, fun e => ⟨T.mem_edgeFinset.mpr e, e.ne⟩⟩
  exact ⟨eq, (in_trees G).mpr ⟨fun _ => T.not_isDiag_of_mem_edgeFinset, by rw [eq]; exact tr⟩⟩
private lemma best_attained : ∃ F ∈ trees G, bestScore G = score G F := by
  classical
  let _ := bag_nonempty G
  obtain ⟨T, _, tr⟩ := (show (⊤ : SimpleGraph ↥(bags G)).Connected
    from connected_top).exists_isTree_le
  obtain ⟨F, m, opt⟩ := (trees G).exists_max_image (score G) ⟨T.edgeFinset, (code_tree G tr).2⟩
  exact ⟨F, m, le_antisymm (Finset.sup_le opt) (Finset.le_sup m)⟩

/-- **One numeric test for chordality, without assuming it in advance.** The best
attainable clique-intersection score plus the number of graph vertices equals total
bag size if and only if a perfect elimination order exists. A maximum-weight tree on
a nonchordal graph does not supply a clique tree.

Source: Mayhew–Probert, [p. 2 and Lemma 2.7, p. 6](https://arxiv.org/pdf/2301.03781v4#page=6); the saturation test combines the two characterizations with the incidence identity. -/
public theorem bestScore_iff : bestScore G + Fintype.card V = mass G ↔ G.IsChordal := by
  classical
  obtain ⟨F, m, eq⟩ := best_attained G; obtain ⟨ok, tr⟩ := (in_trees G).mp m
  have sc := (score_eq G ok).symm.trans eq.symm; have bound := weight_bound G _ tr; rw [sc] at bound
  constructor
  · intro h; exact (chordal_iff G).mpr ⟨_, bound.2.mp h⟩
  · intro h; obtain ⟨T, ct⟩ := (chordal_iff G).mp h
    have sat := (weight_bound G T ct.1).2.mpr ct
    have tree := code_tree G ct.1
    have le : score G T.edgeFinset ≤ bestScore G := Finset.le_sup tree.2
    have w := score_eq G (F := T.edgeFinset) (in_trees G |>.mp tree.2).1; rw [tree.1] at w; omega

end SimpleGraph.CliqueTree

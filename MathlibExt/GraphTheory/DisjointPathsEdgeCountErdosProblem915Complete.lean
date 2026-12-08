/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Two vertices joined by many disjoint paths (Erdős Problem 915)

Erdős Problem 915: let `G` be a graph with `1 + n(m - 1)` vertices and `1 + n · C(m, 2)` edges. Must
`G` contain two points which are connected by `m` disjoint paths?
-/

module

public import MathlibExt.Combinatorics.SimpleGraph.Connectivity
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import MathlibExt.Combinatorics.SimpleGraph.MengerEdge

@[expose] public section

namespace MathlibExt.GraphTheory.DisjointPathsEdgeCountErdosProblem915Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #915, https://www.erdosproblems.com/915 (status
SOLVED). UnsolvedMath record UM-30007086 (`EP-915`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

erdosproblems.com notes that it is unclear whether disjoint means edge-disjoint or internally
vertex-disjoint; both readings are settled, in opposite directions, and each has its own target. The
graph has vertex set `Fin (1 + n (m - 1))` and exactly `1 + n · C(m, 2)` edges, with `m ≥ 2` (the
page's `k_m` and `ℓ_m` are defined for `m ≥ 2`) and `n ≥ 1`. The two points are distinct (for `u =
v` trivial paths would be disjoint), and in the vertex-disjoint reading the `m` paths form an
injective family (otherwise the one-edge path `uv` repeated `m` times would be internally disjoint);
internal disjointness is MathlibExt's `SimpleGraph.InternallyDisjoint`. Compared with the
formal-conjectures statement `ErdosProblems/915.lean` (`erdos_915.variants.edge_disjoint` and
`erdos_915`, equivalent; no code imported).
-/

/-- Erdős Problem 915, edge-disjoint reading: for `m ≥ 2` and `n ≥ 1`, every graph with
`1 + n (m - 1)` vertices and `1 + n · C(m, 2)` edges has two distinct vertices joined by `m`
paths, no two of which share an edge. -/
def edgeDisjointPathsFromEdgeCount : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → ∀ G : SimpleGraph (Fin (1 + n * (m - 1))),
    G.edgeSet.ncard = 1 + n * m.choose 2 →
      ∃ u v, u ≠ v ∧ ∃ P : Fin m → G.Walk u v, (∀ i, (P i).IsPath) ∧
        Pairwise fun i j => List.Disjoint (P i).edges (P j).edges

/-- Erdős Problem 915, internally vertex-disjoint reading: for `m ≥ 2` and `n ≥ 1`, every graph
with `1 + n (m - 1)` vertices and `1 + n · C(m, 2)` edges has two distinct vertices joined by `m`
distinct paths, no two of which share a vertex other than their endpoints
(`SimpleGraph.InternallyDisjoint`, MathlibExt). -/
def internallyDisjointPathsFromEdgeCount : Prop :=
  ∀ m n : ℕ, 2 ≤ m → 1 ≤ n → ∀ G : SimpleGraph (Fin (1 + n * (m - 1))),
    G.edgeSet.ncard = 1 + n * m.choose 2 →
      ∃ u v, u ≠ v ∧ ∃ P : Fin m → G.Walk u v, (∀ i, (P i).IsPath) ∧ Function.Injective P ∧
        Pairwise fun i j => SimpleGraph.InternallyDisjoint (P i) (P j)

section MaderEdgeDisjoint

variable {V : Type*} [Fintype V] [DecidableEq V]

private def cutWeight (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) : ℕ :=
  ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0

private lemma cutWeight_eq_sum_prod (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutWeight G S =
      ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0 := by
  unfold cutWeight
  rw [Fintype.sum_prod_type]
  symm
  calc ∑ u : V, ∑ v : V, (if u ∈ S ∧ v ∉ S ∧ G.Adj u v then 1 else 0)
      = ∑ u : V, if u ∈ S then ∑ v : V, (if v ∉ S ∧ G.Adj u v then 1 else 0) else 0 := by
        refine Finset.sum_congr rfl fun u _ => ?_
        by_cases hu : u ∈ S <;> simp [hu]
    _ = ∑ u ∈ Finset.univ.filter (fun u => u ∈ S),
          ∑ v : V, (if v ∉ S ∧ G.Adj u v then 1 else 0) := by
        rw [← Finset.sum_filter]
    _ = ∑ u ∈ S, ∑ v ∈ Finset.univ \ S, if G.Adj u v then 1 else 0 := by
        have hfilt : Finset.univ.filter (fun u => u ∈ S) = S := by ext u; simp
        rw [hfilt]
        refine Finset.sum_congr rfl fun u _ => ?_
        have h2 : (∑ v : V, if v ∉ S ∧ G.Adj u v then 1 else 0) =
            ∑ v : V, if v ∈ Finset.univ \ S then (if G.Adj u v then 1 else 0) else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          by_cases hv : v ∈ S <;> simp [hv]
        rw [h2, ← Finset.sum_filter]
        have hfilt2 : Finset.univ.filter (fun v => v ∈ Finset.univ \ S) = Finset.univ \ S := by
          ext v; simp
        rw [hfilt2]

private lemma cutWeight_compl (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    cutWeight G (Finset.univ \ S) = cutWeight G S := by
  rw [cutWeight_eq_sum_prod, cutWeight_eq_sum_prod]
  refine Fintype.sum_equiv (Equiv.prodComm V V) _ _ fun ⟨u, v⟩ => ?_
  simp only [Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap, Finset.mem_sdiff,
    Finset.mem_univ, true_and, not_not]
  by_cases hu : u ∈ S <;> by_cases hv : v ∈ S <;> by_cases hadj : G.Adj u v
  · simp [hu, hv]
  · simp [hu, hv]
  · have hvu : G.Adj v u := hadj.symm
    simp [hu, hv, hadj, hvu]
  · have hvu : ¬ G.Adj v u := fun h => hadj h.symm
    simp [hu, hv, hadj, hvu]
  · have hvu : G.Adj v u := hadj.symm
    simp [hu, hv, hadj, hvu]
  · have hvu : ¬ G.Adj v u := fun h => hadj h.symm
    simp [hu, hv, hadj, hvu]
  · simp [hu, hv]
  · simp [hu, hv]

private lemma cutWeight_submod (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) :
    cutWeight G (A ∩ B) + cutWeight G (A ∪ B) ≤ cutWeight G A + cutWeight G B := by
  simp only [cutWeight_eq_sum_prod, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun ⟨u, v⟩ _ => ?_
  by_cases huA : u ∈ A <;> by_cases huB : u ∈ B <;>
    by_cases hvA : v ∈ A <;> by_cases hvB : v ∈ B <;>
    by_cases hadj : G.Adj u v <;>
    simp [huA, huB, hvA, hvB, hadj]

private def IsMinCut (G : SimpleGraph V) [DecidableRel G.Adj] (x y : V) (U : Finset V) : Prop :=
  x ∈ U ∧ y ∉ U ∧ ∀ W : Finset V, x ∈ W → y ∉ W → cutWeight G U ≤ cutWeight G W

private lemma exists_minCut (G : SimpleGraph V) [DecidableRel G.Adj] {x y : V} (hxy : x ≠ y) :
    ∃ U : Finset V, IsMinCut G x y U := by
  let S : Finset (Finset V) := Finset.univ.filter fun W => x ∈ W ∧ y ∉ W
  have hne : S.Nonempty := ⟨{x}, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hxy.symm]⟩⟩
  obtain ⟨U, hU_mem, hU_min⟩ := Finset.exists_min_image S (cutWeight G) hne
  have hU_cond := (Finset.mem_filter.mp hU_mem).2
  exact ⟨U, hU_cond.1, hU_cond.2, fun W hx hy =>
    hU_min W (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx, hy⟩)⟩

private lemma uncross_sdiff {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {U X : Finset V}
    (hU : IsMinCut G x y U) (hx : x ∉ X) :
    cutWeight G (X \ U) ≤ cutWeight G X := by
  rcases hU with ⟨hxU, hyU, hmin⟩
  by_cases hyX : y ∈ X
  · have h1 : cutWeight G U ≤ cutWeight G (U ∩ (Finset.univ \ X)) :=
      hmin _ (Finset.mem_inter.mpr ⟨hxU, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩)
        (fun h => hyU (Finset.mem_inter.mp h).1)
    have hsub := cutWeight_submod G U (Finset.univ \ X)
    have hcompl : Finset.univ \ (U ∪ (Finset.univ \ X)) = X \ U := by
      ext v; simp [and_comm]
    rw [← hcompl, cutWeight_compl]
    rw [cutWeight_compl] at hsub
    omega
  · have h1 : cutWeight G (Finset.univ \ U) ≤ cutWeight G ((Finset.univ \ U) ∪ X) := by
      rw [cutWeight_compl]
      have hcomp := hmin (Finset.univ \ ((Finset.univ \ U) ∪ X))
        (by simp [hxU, hx]) (by simp [hyU])
      rwa [cutWeight_compl] at hcomp
    have hsub := cutWeight_submod G (Finset.univ \ U) X
    have hinter : (Finset.univ \ U) ∩ X = X \ U := by ext v; simp [and_comm]
    rw [hinter] at hsub
    omega

private lemma uncross_union {G : SimpleGraph V} [DecidableRel G.Adj] {x y : V} {U X : Finset V}
    (hU : IsMinCut G x y U) (hx : x ∈ X) :
    cutWeight G (X ∪ U) ≤ cutWeight G X := by
  have h := uncross_sdiff (X := Finset.univ \ X) hU (by simp [hx])
  have hcompl : Finset.univ \ (X ∪ U) = (Finset.univ \ X) \ U := by
    ext v; simp [not_or]
  rw [← cutWeight_compl G (X ∪ U), hcompl]
  rwa [cutWeight_compl] at h

private lemma uncross_family {G : SimpleGraph V} [DecidableRel G.Adj] {ι : Type*}
    (I : Finset ι) (U : ι → Finset V) (x y : ι → V)
    (hmin : ∀ i ∈ I, IsMinCut G (x i) (y i) (U i))
    (hdisj : ∀ i ∈ I, ∀ j ∈ I, i ≠ j → Disjoint (U i) (U j))
    (X : Finset V) :
    ∃ X' : Finset V, cutWeight G X' ≤ cutWeight G X ∧
      (∀ v, (∀ i ∈ I, v ∉ U i) → (v ∈ X' ↔ v ∈ X)) ∧
      (∀ i ∈ I, U i ⊆ X' ∨ Disjoint (U i) X') := by
  classical
  induction I using Finset.induction_on generalizing X with
  | empty => exact ⟨X, le_rfl, fun _ _ => Iff.rfl, fun _ h => absurd h (Finset.notMem_empty _)⟩
  | @insert a sI ha ih =>
    have hUa := hmin a (Finset.mem_insert_self a sI)
    let X1 : Finset V := if x a ∈ X then X ∪ U a else X \ U a
    have hX1_le : cutWeight G X1 ≤ cutWeight G X := by
      dsimp only [X1]
      split_ifs with hxa
      · exact uncross_union hUa hxa
      · exact uncross_sdiff hUa hxa
    have hX1_out : ∀ v, v ∉ U a → (v ∈ X1 ↔ v ∈ X) := by
      intro v hv
      dsimp only [X1]
      split_ifs <;> simp [hv]
    have hX1_a : U a ⊆ X1 ∨ Disjoint (U a) X1 := by
      dsimp only [X1]
      split_ifs
      · exact Or.inl Finset.subset_union_right
      · exact Or.inr (Finset.disjoint_left.mpr fun v hv1 hv2 => (Finset.mem_sdiff.mp hv2).2 hv1)
    obtain ⟨X', hle', hout', hsep'⟩ := ih
      (fun i hi => hmin i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij =>
        hdisj i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      X1
    refine ⟨X', hle'.trans hX1_le, ?_, ?_⟩
    · intro v hv
      have hva : v ∉ U a := hv a (Finset.mem_insert_self a sI)
      have hvs : ∀ i ∈ sI, v ∉ U i := fun i hi => hv i (Finset.mem_insert_of_mem hi)
      exact (hout' v hvs).trans (hX1_out v hva)
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · have hUa_out : ∀ v ∈ U i, ∀ j ∈ sI, v ∉ U j := fun v hv j hj hvj =>
          Finset.disjoint_left.mp
            (hdisj i (Finset.mem_insert_self i sI) j (Finset.mem_insert_of_mem hj)
              (fun h => ha (h ▸ hj))) hv hvj
        rcases hX1_a with hsub | hdis
        · exact Or.inl fun v hv => (hout' v (hUa_out v hv)).mpr (hsub hv)
        · exact Or.inr (Finset.disjoint_left.mpr fun v hv hv' =>
            Finset.disjoint_left.mp hdis hv ((hout' v (hUa_out v hv)).mp hv'))
      · exact hsep' i his

private lemma reachable_of_color {W : Type*} {H : SimpleGraph W} (col : W → Bool)
    (hcol : ∀ u v, H.Adj u v → col u = col v) {a b : W} (hr : H.Reachable a b) :
    col a = col b := by
  obtain ⟨p⟩ := hr
  induction p with
  | nil => rfl
  | cons hadj _ ih => exact (hcol _ _ hadj).trans ih

private structure SuperTree (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) where
  P : Fin k → Finset V
  T : SimpleGraph (Fin k)
  hT : T.IsTree
  hnonempty : ∀ i, (P i).Nonempty
  hdisj : Pairwise fun i j => Disjoint (P i) (P j)
  hcover : ∀ v : V, ∃ i, v ∈ P i
  hcut : ∀ a b : Fin k, T.Adj a b →
    ∃ x y : V, IsMinCut G x y
      ((@Finset.filter _ (fun c => (T.deleteEdges {s(a, b)}).Reachable a c)
        (Classical.decPred _) Finset.univ).biUnion P)

private def superTree_base (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    SuperTree G 1 where
  P _ := Finset.univ
  T := ⊥
  hT := SimpleGraph.IsTree.of_subsingleton
  hnonempty _ := Finset.univ_nonempty
  hdisj i j hij := absurd (Subsingleton.elim i j) hij
  hcover v := ⟨0, Finset.mem_univ v⟩
  hcut _ _ h := absurd h (by simp)

private lemma tree_neighbor_comps_disjoint {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {i₀ j₁ j₂ : W} (h1 : T.Adj i₀ j₁) (h2 : T.Adj i₀ j₂) (hne : j₁ ≠ j₂) :
    ∀ c : W, ¬((T.deleteEdges {s(j₁, i₀)}).Reachable j₁ c ∧
      (T.deleteEdges {s(j₂, i₀)}).Reachable j₂ c) := by
  classical
  rintro c ⟨⟨p1⟩, ⟨p2⟩⟩
  have hnot_i0_1 : i₀ ∉ (p1.map (SimpleGraph.Hom.ofLE
      (SimpleGraph.deleteEdges_le _))).support := by
    intro hmem
    have hreach : (T.deleteEdges {s(j₁, i₀)}).Reachable j₁ i₀ := by
      have hm' : i₀ ∈ p1.support := by simpa using hmem
      exact ⟨p1.takeUntil i₀ hm'⟩
    have hbr := SimpleGraph.isBridge_iff.mp
      ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic)
        (show s(j₁, i₀) ∈ T.edgeSet from h1.symm))
    exact hbr hreach
  have hnot_i0_2 : i₀ ∉ (p2.map (SimpleGraph.Hom.ofLE
      (SimpleGraph.deleteEdges_le _))).support := by
    intro hmem
    have hreach : (T.deleteEdges {s(j₂, i₀)}).Reachable j₂ i₀ := by
      have hm' : i₀ ∈ p2.support := by simpa using hmem
      exact ⟨p2.takeUntil i₀ hm'⟩
    have hbr := SimpleGraph.isBridge_iff.mp
      ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp hT.isAcyclic)
        (show s(j₂, i₀) ∈ T.edgeSet from h2.symm))
    exact hbr hreach
  let r1 := (p1.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toPath
  let r2 := (p2.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toPath
  have hr1_path : (SimpleGraph.Walk.cons h1 r1.1).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨r1.2, fun hm => hnot_i0_1 (SimpleGraph.Walk.support_toPath_subset_support _ hm)⟩
  have hr2_path : (SimpleGraph.Walk.cons h2 r2.1).IsPath := by
    rw [SimpleGraph.Walk.cons_isPath_iff]
    exact ⟨r2.2, fun hm => hnot_i0_2 (SimpleGraph.Walk.support_toPath_subset_support _ hm)⟩
  have heq : (⟨_, hr1_path⟩ : T.Path i₀ c) = ⟨_, hr2_path⟩ :=
    (hT.isAcyclic.subsingleton_path i₀ c).elim _ _
  have hsup := congrArg (fun p => p.1.support) heq
  simp only [SimpleGraph.Walk.support_cons, List.cons.injEq] at hsup
  have hhead : j₁ = j₂ := by
    have h1' := congrArg (fun l => l.head?) hsup.2
    have hr1h : r1.1.support.head? = some j₁ := by
      cases r1.1 <;> simp [SimpleGraph.Walk.support_cons]
    have hr2h : r2.1.support.head? = some j₂ := by
      cases r2.1 <;> simp [SimpleGraph.Walk.support_cons]
    rw [hr1h, hr2h] at h1'
    exact Option.some.inj h1'
  exact hne hhead

private lemma tree_deleteEdge_partition {W : Type*} {T : SimpleGraph W}
    (hT : T.IsTree) {a b : W} (hab : T.Adj a b) (c : W) :
    (T.deleteEdges {s(a, b)}).Reachable a c ∨ (T.deleteEdges {s(a, b)}).Reachable b c := by
  classical
  obtain ⟨p, hp⟩ := (hT.existsUnique_path a c).exists
  by_cases hmem : s(a, b) ∈ p.edges
  · right
    have hb_mem : b ∈ p.support :=
      SimpleGraph.Walk.fst_mem_support_of_mem_edges p (by rwa [Sym2.eq_swap])
    let q := p.dropUntil b hb_mem
    have hq_not : s(a, b) ∉ q.edges := by
      have hsub := SimpleGraph.Walk.take_spec p hb_mem
      have ha_in_take : a ∈ (p.takeUntil b hb_mem).support := SimpleGraph.Walk.start_mem_support _
      intro hq_mem
      have ha_in_drop : a ∈ q.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges q hq_mem
      have hnd := hp.support_nodup
      have hne_ab : a ≠ b := hab.ne
      cases hq_def : q with
      | nil => simp [hq_def] at hq_mem
      | cons hbc q' =>
        have htail : (p.takeUntil b hb_mem).support ++ q'.support = p.support := by
          have h := congrArg SimpleGraph.Walk.support hsub
          rw [SimpleGraph.Walk.support_append] at h
          change (p.takeUntil b hb_mem).support ++ q.support.tail = p.support at h
          rw [hq_def, SimpleGraph.Walk.support_cons, List.tail_cons] at h
          exact h
        rw [← htail, List.nodup_append] at hnd
        have ha_q' : a ∈ q'.support := by
          rw [hq_def, SimpleGraph.Walk.support_cons, List.mem_cons] at ha_in_drop
          exact ha_in_drop.resolve_left hne_ab
        exact hnd.2.2 a ha_in_take a ha_q' rfl
    exact ⟨q.transfer (T.deleteEdges {s(a, b)}) fun e he => by
      simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨SimpleGraph.Walk.edges_subset_edgeSet q he, fun h => hq_not (h ▸ he)⟩⟩
  · left
    exact ⟨p.transfer (T.deleteEdges {s(a, b)}) fun e he => by
      simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
      exact ⟨SimpleGraph.Walk.edges_subset_edgeSet p he, fun h => hmem (h ▸ he)⟩⟩

private lemma superTree_step (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (ST : SuperTree G k) (i₀ : Fin k) (hcard : 2 ≤ (ST.P i₀).card) :
    Nonempty (SuperTree G (k + 1)) := by
  classical
  obtain ⟨s, hs, t, ht, hst⟩ := Finset.one_lt_card.mp (by omega : 1 < (ST.P i₀).card)
  obtain ⟨X₀, hX₀⟩ := exists_minCut G hst
  let N : Finset (Fin k) := Finset.univ.filter (ST.T.Adj i₀)
  let comp : Fin k → Finset (Fin k) := fun j =>
    Finset.univ.filter fun c => (ST.T.deleteEdges {s(j, i₀)}).Reachable j c
  let U : Fin k → Finset V := fun j => (comp j).biUnion ST.P
  have hminU : ∀ j ∈ N, ∃ x y : V, IsMinCut G x y (U j) := fun j hj => by
    convert ST.hcut j i₀ ((Finset.mem_filter.mp hj).2).symm
  choose xU yU hxyU using hminU
  let xU' : Fin k → V := fun j => if hj : j ∈ N then xU j hj else s
  let yU' : Fin k → V := fun j => if hj : j ∈ N then yU j hj else t
  have hminU' : ∀ j ∈ N, IsMinCut G (xU' j) (yU' j) (U j) := fun j hj => by
    simp only [xU', yU', hj, ↓reduceDIte]; exact hxyU j hj
  have hcomp_disj : ∀ j₁ ∈ N, ∀ j₂ ∈ N, j₁ ≠ j₂ → Disjoint (comp j₁) (comp j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro c hc1 hc2
    exact tree_neighbor_comps_disjoint ST.hT
      (Finset.mem_filter.mp hj₁).2 (Finset.mem_filter.mp hj₂).2 hne c
      ⟨(Finset.mem_filter.mp hc1).2, (Finset.mem_filter.mp hc2).2⟩
  have hU_disj : ∀ j₁ ∈ N, ∀ j₂ ∈ N, j₁ ≠ j₂ → Disjoint (U j₁) (U j₂) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    obtain ⟨c1, hc1, hvc1⟩ := Finset.mem_biUnion.mp hv1
    obtain ⟨c2, hc2, hvc2⟩ := Finset.mem_biUnion.mp hv2
    have hc_ne : c1 ≠ c2 := fun h =>
      Finset.disjoint_left.mp (hcomp_disj j₁ hj₁ j₂ hj₂ hne) hc1 (h ▸ hc2)
    exact Finset.disjoint_left.mp (ST.hdisj hc_ne) hvc1 hvc2
  have hi₀_not_comp : ∀ j ∈ N, i₀ ∉ comp j := by
    intro j hj hmem
    have hbr := SimpleGraph.isBridge_iff.mp
      ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp ST.hT.isAcyclic)
        (show s(j, i₀) ∈ ST.T.edgeSet from ((Finset.mem_filter.mp hj).2).symm))
    exact hbr (Finset.mem_filter.mp hmem).2
  have hPi₀_out : ∀ v ∈ ST.P i₀, ∀ j ∈ N, v ∉ U j := by
    intro v hv j hj hvU
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hvU
    have hne : c ≠ i₀ := fun h => hi₀_not_comp j hj (h ▸ hc)
    exact Finset.disjoint_left.mp (ST.hdisj hne) hvc hv
  obtain ⟨X, hX_le, hX_out, hX_sep⟩ := uncross_family N U xU' yU' hminU' hU_disj X₀
  have hsX : s ∈ X := (hX_out s (hPi₀_out s hs)).mpr hX₀.1
  have htX : t ∉ X := fun h => hX₀.2.1 ((hX_out t (hPi₀_out t ht)).mp h)
  have hX_min : IsMinCut G s t X := ⟨hsX, htX, fun W hw1 hw2 => hX_le.trans (hX₀.2.2 W hw1 hw2)⟩
  let sideX : Fin k → Bool := fun j => decide (U j ⊆ X)
  let π : Fin (k + 1) → Fin k := Fin.lastCases i₀ id
  let P' : Fin (k + 1) → Finset V :=
    Fin.lastCases (ST.P i₀ \ X) fun a => if a = i₀ then ST.P i₀ ∩ X else ST.P a
  let inX : Fin (k + 1) → Bool :=
    Fin.lastCases false fun a =>
      if a = i₀ then true else decide (∃ j ∈ N, a ∈ comp j ∧ sideX j = true)
  have hother_unique : ∀ a : Fin k, a ≠ i₀ → ∃! j, j ∈ N ∧ a ∈ comp j := by
    intro a ha
    obtain ⟨p, hp⟩ := (ST.hT.existsUnique_path i₀ a).exists
    cases p with
    | nil => exact absurd rfl ha
    | @cons _ j _ hij q =>
      have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩
      have hq_not : i₀ ∉ q.support := (SimpleGraph.Walk.cons_isPath_iff hij q).mp hp |>.2
      have hqa : a ∈ comp j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨q.transfer _ fun e he => ?_⟩⟩
        simp only [SimpleGraph.edgeSet_deleteEdges, Set.mem_sdiff, Set.mem_singleton_iff]
        refine ⟨SimpleGraph.Walk.edges_subset_edgeSet q he, fun h => ?_⟩
        exact hq_not (SimpleGraph.Walk.mem_support_of_mem_edges he
          (by rw [h]; exact Sym2.mem_iff.mpr (Or.inr rfl)))
      refine ⟨j, ⟨hjN, hqa⟩, fun j' ⟨hj'N, hj'a⟩ => ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hcomp_disj j' hj'N j hjN hne) hj'a hqa
  let adj' : Fin (k + 1) → Fin (k + 1) → Prop := fun u v =>
    (u = i₀.castSucc ∧ v = Fin.last k) ∨
    (u = Fin.last k ∧ v = i₀.castSucc) ∨
    (∃ a b : Fin k, a ≠ i₀ ∧ b ≠ i₀ ∧ ST.T.Adj a b ∧ u = a.castSucc ∧ v = b.castSucc) ∨
    (∃ j : Fin k, ST.T.Adj i₀ j ∧ sideX j = true ∧
      ((u = i₀.castSucc ∧ v = j.castSucc) ∨ (u = j.castSucc ∧ v = i₀.castSucc))) ∨
    (∃ j : Fin k, ST.T.Adj i₀ j ∧ sideX j = false ∧
      ((u = Fin.last k ∧ v = j.castSucc) ∨ (u = j.castSucc ∧ v = Fin.last k)))
  let T' : SimpleGraph (Fin (k + 1)) :=
    { Adj := adj'
      symm := ⟨by
        intro u v h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, ha, hb, hab, rfl, rfl⟩ |
          ⟨j, hj, hsj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, hsj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact Or.inr (Or.inr (Or.inl ⟨b, a, hb, ha, hab.symm, rfl, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, hsj, Or.inr ⟨rfl, rfl⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j, hj, hsj, Or.inl ⟨rfl, rfl⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, hsj, Or.inr ⟨rfl, rfl⟩⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨j, hj, hsj, Or.inl ⟨rfl, rfl⟩⟩)))⟩
      loopless := ⟨by
        intro u h
        rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨a, b, _, _, hab, h1, h2⟩ |
          ⟨j, hj, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩ | ⟨j, hj, _, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
        · exact Fin.castSucc_ne_last i₀ (h1.symm.trans h2)
        · exact Fin.castSucc_ne_last i₀ (h2.symm.trans h1)
        · exact hab.ne (Fin.castSucc_inj.mp (h1.symm.trans h2))
        · exact hj.ne (Fin.castSucc_inj.mp (h1.symm.trans h2))
        · exact hj.ne (Fin.castSucc_inj.mp (h2.symm.trans h1))
        · exact Fin.castSucc_ne_last j (h2.symm.trans h1)
        · exact Fin.castSucc_ne_last j (h1.symm.trans h2)⟩ }
  have hpi_cast : ∀ a : Fin k, π a.castSucc = a := fun a => Fin.lastCases_castSucc a
  have hpi_last : π (Fin.last k) = i₀ := Fin.lastCases_last
  have hnew_adj : T'.Adj i₀.castSucc (Fin.last k) := Or.inl ⟨rfl, rfl⟩
  have hinX_eq : ∀ u v : Fin (k + 1), T'.Adj u v →
      s(u, v) ≠ s(i₀.castSucc, Fin.last k) → inX u = inX v := by
    intro u v huv hne
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, ha, hb, hab, rfl, rfl⟩ |
      ⟨j, hj, hsj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, hsj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact absurd Sym2.eq_swap hne
    · obtain ⟨j, ⟨hjN, hja⟩, hjuniq⟩ := hother_unique a ha
      have hjb : b ∈ comp j := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hja).2.trans (SimpleGraph.Adj.reachable ?_)⟩
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff]
        refine ⟨hab, fun h => ?_⟩
        rcases Sym2.eq_iff.mp h with ⟨_, rfl⟩ | ⟨rfl, _⟩
        · exact hb rfl
        · exact ha rfl
      have h1 : inX a.castSucc = sideX j := by
        simp only [inX, Fin.lastCases_castSucc, ha, ite_false]
        by_cases hs : sideX j = true
        · rw [hs]; simp only [decide_eq_true_eq]; exact ⟨j, hjN, hja, hs⟩
        · have hs' : sideX j = false := Bool.eq_false_iff.mpr hs
          rw [hs']
          simp only [decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
          intro j' hj'N hj'a
          have heq := hjuniq j' ⟨hj'N, hj'a⟩
          subst heq; exact hs'
      have h2 : inX b.castSucc = sideX j := by
        obtain ⟨j', ⟨hj'N, hj'b⟩, hj'uniq⟩ := hother_unique b hb
        have heq : j = j' := hj'uniq j ⟨hjN, hjb⟩
        subst heq
        simp only [inX, Fin.lastCases_castSucc, hb, ite_false]
        by_cases hs : sideX j = true
        · rw [hs]; simp only [decide_eq_true_eq]; exact ⟨j, hjN, hjb, hs⟩
        · have hs' : sideX j = false := Bool.eq_false_iff.mpr hs
          rw [hs']
          simp only [decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
          intro j'' hj''N hj''b
          have heq' := hj'uniq j'' ⟨hj''N, hj''b⟩
          subst heq'; exact hs'
      exact h1.trans h2.symm
    · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hjj : j ∈ comp j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      simp only [inX, Fin.lastCases_castSucc, ite_true, hj.ne.symm, ite_false]
      symm; simp only [decide_eq_true_eq]; exact ⟨j, hjN, hjj, hsj⟩
    · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hjj : j ∈ comp j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      simp only [inX, Fin.lastCases_castSucc, ite_true, hj.ne.symm, ite_false]
      simp only [decide_eq_true_eq]; exact ⟨j, hjN, hjj, hsj⟩
    · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hjj : j ∈ comp j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      obtain ⟨_, _, hjuniq⟩ := hother_unique j hj.ne.symm
      simp only [inX, Fin.lastCases_last, Fin.lastCases_castSucc, hj.ne.symm, ite_false]
      symm
      simp only [decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
      intro j' hj'N hj'j
      have heq := hjuniq j' ⟨hj'N, hj'j⟩
      have heq2 := hjuniq j ⟨hjN, hjj⟩
      rw [heq, ← heq2, hsj]
    · have hjN : j ∈ N := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩
      have hjj : j ∈ comp j :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩
      obtain ⟨_, _, hjuniq⟩ := hother_unique j hj.ne.symm
      simp only [inX, Fin.lastCases_last, Fin.lastCases_castSucc, hj.ne.symm, ite_false]
      simp only [decide_eq_false_iff_not, not_exists, not_and, Bool.not_eq_true]
      intro j' hj'N hj'j
      have heq := hjuniq j' ⟨hj'N, hj'j⟩
      have heq2 := hjuniq j ⟨hjN, hjj⟩
      rw [heq, ← heq2, hsj]
  have hpi_adj : ∀ u v : Fin (k + 1), T'.Adj u v →
      s(u, v) ≠ s(i₀.castSucc, Fin.last k) → ST.T.Adj (π u) (π v) := by
    intro u v huv hne
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨a, b, _, _, hab, rfl, rfl⟩ |
      ⟨j, hj, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨j, hj, _, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact absurd rfl hne
    · exact absurd Sym2.eq_swap hne
    · simpa [hpi_cast] using hab
    · simpa [hpi_cast] using hj
    · simpa [hpi_cast] using hj.symm
    · simpa [hpi_last, hpi_cast] using hj
    · simpa [hpi_last, hpi_cast] using hj.symm
  have hT'_conn : T'.Connected := by
    refine ⟨fun u v => ?_⟩
    have hlift : ∀ a b : Fin k, ST.T.Adj a b → T'.Reachable a.castSucc b.castSucc := by
      intro a b hab
      by_cases ha : a = i₀
      · subst ha
        by_cases hsj : sideX b = true
        · exact SimpleGraph.Adj.reachable
            (Or.inr (Or.inr (Or.inr (Or.inl ⟨b, hab, hsj, Or.inl ⟨rfl, rfl⟩⟩))))
        · have hsj' : sideX b = false := Bool.eq_false_iff.mpr hsj
          exact (SimpleGraph.Adj.reachable hnew_adj).trans
            (SimpleGraph.Adj.reachable
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨b, hab, hsj', Or.inl ⟨rfl, rfl⟩⟩)))))
      · by_cases hb : b = i₀
        · subst hb
          by_cases hsj : sideX a = true
          · exact SimpleGraph.Adj.reachable
              (Or.inr (Or.inr (Or.inr (Or.inl ⟨a, hab.symm, hsj, Or.inr ⟨rfl, rfl⟩⟩))))
          · have hsj' : sideX a = false := Bool.eq_false_iff.mpr hsj
            exact (SimpleGraph.Adj.reachable
              (Or.inr (Or.inr (Or.inr (Or.inr ⟨a, hab.symm, hsj', Or.inr ⟨rfl, rfl⟩⟩))))).trans
              (SimpleGraph.Adj.reachable hnew_adj.symm)
        · exact SimpleGraph.Adj.reachable (Or.inr (Or.inr (Or.inl ⟨a, b, ha, hb, hab, rfl, rfl⟩)))
    have hreach_cast : ∀ a b : Fin k, T'.Reachable a.castSucc b.castSucc := by
      intro a b
      obtain ⟨p⟩ := ST.hT.1 a b
      induction p with
      | nil => exact SimpleGraph.Reachable.refl _
      | cons hab _ ih => exact (hlift _ _ hab).trans ih
    have hu : T'.Reachable u (π u).castSucc := by
      refine Fin.lastCases ?_ (fun a => by rw [hpi_cast]) u
      rw [hpi_last]; exact SimpleGraph.Adj.reachable hnew_adj.symm
    have hv : T'.Reachable (π v).castSucc v := by
      refine Fin.lastCases ?_ (fun a => by rw [hpi_cast]) v
      rw [hpi_last]; exact SimpleGraph.Adj.reachable hnew_adj
    exact hu.trans ((hreach_cast (π u) (π v)).trans hv)
  have hT'_acyc : T'.IsAcyclic := by
    rw [SimpleGraph.isAcyclic_iff_forall_adj_isBridge]
    intro u v huv
    rw [SimpleGraph.isBridge_iff]
    intro hreach
    by_cases hnew : s(u, v) = s(i₀.castSucc, Fin.last k)
    · have hcol := reachable_of_color inX (fun x y hxy => by
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
        exact hinX_eq x y hxy.1 (hnew ▸ hxy.2)) hreach
      rcases Sym2.eq_iff.mp hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [inX] at hcol
      · simp [inX] at hcol
    · have hp_adj : ST.T.Adj (π u) (π v) := hpi_adj u v huv hnew
      let col : Fin (k + 1) → Bool := fun w =>
        decide ((ST.T.deleteEdges {s(π u, π v)}).Reachable (π u) (π w))
      have hcol := reachable_of_color col (fun x y hxy => by
        simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
        by_cases hxy_new : s(x, y) = s(i₀.castSucc, Fin.last k)
        · rcases Sym2.eq_iff.mp hxy_new with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · simp [col, hpi_cast, hpi_last]
          · simp [col, hpi_cast, hpi_last]
        · have hxy_pi : ST.T.Adj (π x) (π y) := hpi_adj x y hxy.1 hxy_new
          have hxy_ne : s(π x, π y) ≠ s(π u, π v) := by
            intro heq
            apply hxy.2
            have hpi_inj : ∀ w₁ w₂ : Fin (k + 1), T'.Adj w₁ w₂ →
                s(w₁, w₂) ≠ s(i₀.castSucc, Fin.last k) →
                s(π w₁, π w₂) = s(π u, π v) → s(w₁, w₂) = s(u, v) := by
              intro w₁ w₂ hw hwn hpeq
              have hside_eq : ∀ a : Fin k, a ≠ i₀ → ∀ w : Fin (k + 1),
                  π w = a → w = a.castSucc := by
                intro a ha w hw
                refine Fin.lastCases ?_ (fun b hb => ?_) w hw
                · rw [hpi_last]; intro h; exact absurd h.symm ha
                · rw [hpi_cast] at hb; rw [hb]
              have hunique_i0 : ∀ j : Fin k, ST.T.Adj i₀ j → ∀ w : Fin (k + 1),
                  T'.Adj w j.castSucc → π w = i₀ →
                  w = if sideX j = true then i₀.castSucc else Fin.last k := by
                intro j hj_adj w hw hw_pi
                rcases hw with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨a, b, ha, _, _, rfl, h2⟩ |
                  ⟨j', _, hsj', ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨j', _, hsj', ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
                · exact absurd h2 (Fin.castSucc_ne_last j)
                · exact absurd (Fin.castSucc_inj.mp h2).symm hj_adj.ne
                · exact absurd (by simpa [hpi_cast] using hw_pi) ha
                · rw [Fin.castSucc_inj.mp h2, hsj']; rfl
                · exact absurd (Fin.castSucc_inj.mp h2).symm hj_adj.ne
                · rw [Fin.castSucc_inj.mp h2, hsj']; rfl
                · exact absurd h2 (Fin.castSucc_ne_last j)
              rcases Sym2.eq_iff.mp hpeq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hu0 : π u = i₀
                · have hv0 : π v ≠ i₀ := fun h => hp_adj.ne (hu0.trans h.symm)
                  have hw2 : w₂ = (π v).castSucc := hside_eq (π v) hv0 w₂ h2
                  have hv_eq : v = (π v).castSucc := hside_eq (π v) hv0 v rfl
                  have hw1 := hunique_i0 (π v) (hu0 ▸ hp_adj) w₁ (hw2 ▸ hw) (h1.trans hu0)
                  have hu_eq := hunique_i0 (π v) (hu0 ▸ hp_adj) u (hv_eq ▸ huv) hu0
                  rw [hw1, ← hu_eq, hw2, ← hv_eq]
                · by_cases hv0 : π v = i₀
                  · have hw1 : w₁ = (π u).castSucc := hside_eq (π u) hu0 w₁ h1
                    have hu_eq : u = (π u).castSucc := hside_eq (π u) hu0 u rfl
                    have hw2 := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) w₂
                      (hw1 ▸ hw.symm) (h2.trans hv0)
                    have hv_eq := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) v
                      (hu_eq ▸ huv.symm) hv0
                    rw [hw1, ← hu_eq, hw2, ← hv_eq]
                  · rw [hside_eq (π u) hu0 w₁ h1, ← hside_eq (π u) hu0 u rfl,
                      hside_eq (π v) hv0 w₂ h2, ← hside_eq (π v) hv0 v rfl]
              · by_cases hu0 : π u = i₀
                · have hv0 : π v ≠ i₀ := fun h => hp_adj.ne (hu0.trans h.symm)
                  have hw1 : w₁ = (π v).castSucc := hside_eq (π v) hv0 w₁ h1
                  have hv_eq : v = (π v).castSucc := hside_eq (π v) hv0 v rfl
                  have hw2 := hunique_i0 (π v) (hu0 ▸ hp_adj) w₂
                    (hw1 ▸ hw.symm) (h2.trans hu0)
                  have hu_eq := hunique_i0 (π v) (hu0 ▸ hp_adj) u (hv_eq ▸ huv) hu0
                  rw [hw1, ← hv_eq, hw2, ← hu_eq, Sym2.eq_swap]
                · by_cases hv0 : π v = i₀
                  · have hw2 : w₂ = (π u).castSucc := hside_eq (π u) hu0 w₂ h2
                    have hu_eq : u = (π u).castSucc := hside_eq (π u) hu0 u rfl
                    have hw1 := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) w₁
                      (hw2 ▸ hw) (h1.trans hv0)
                    have hv_eq := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) v
                      (hu_eq ▸ huv.symm) hv0
                    rw [hw1, ← hv_eq, hw2, ← hu_eq, Sym2.eq_swap]
                  · rw [hside_eq (π v) hv0 w₁ h1, ← hside_eq (π v) hv0 v rfl,
                      hside_eq (π u) hu0 w₂ h2, ← hside_eq (π u) hu0 u rfl, Sym2.eq_swap]
            exact hpi_inj x y hxy.1 hxy_new heq
          have hdel : (ST.T.deleteEdges {s(π u, π v)}).Adj (π x) (π y) := by
            simp [SimpleGraph.deleteEdges_adj, hxy_pi, hxy_ne]
          simp only [col]
          exact decide_eq_decide.mpr
            ⟨fun h => h.trans hdel.reachable, fun h => h.trans hdel.symm.reachable⟩) hreach
      have hbr := SimpleGraph.isBridge_iff.mp
        ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp ST.hT.isAcyclic)
          (show s(π u, π v) ∈ ST.T.edgeSet from hp_adj))
      simp only [col, SimpleGraph.Reachable.refl, decide_true] at hcol
      exact hbr (of_decide_eq_true hcol.symm)
  have hT'_tree : T'.IsTree := ⟨hT'_conn, hT'_acyc⟩
  refine ⟨⟨P', T', hT'_tree, ?_, ?_, ?_, ?_⟩⟩
  · intro u
    refine Fin.lastCases ?_ (fun a => ?_) u
    · simp only [P', Fin.lastCases_last]
      exact ⟨t, Finset.mem_sdiff.mpr ⟨ht, htX⟩⟩
    · simp only [P', Fin.lastCases_castSucc]
      split_ifs with ha
      · subst ha; exact ⟨s, Finset.mem_inter.mpr ⟨hs, hsX⟩⟩
      · exact ST.hnonempty a
  · intro u v huv
    revert huv
    refine Fin.lastCases ?_ (fun a => ?_) u <;> refine Fin.lastCases ?_ (fun b => ?_) v
    · intro huv; exact absurd rfl huv
    · intro _
      simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
      split_ifs with hb
      · subst hb; exact Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (Finset.mem_sdiff.mp hw1).2 (Finset.mem_inter.mp hw2).2
      · exact (ST.hdisj (Ne.symm hb)).mono_left Finset.sdiff_subset
    · intro _
      simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
      split_ifs with ha
      · subst ha; exact Finset.disjoint_left.mpr fun w hw1 hw2 =>
          (Finset.mem_sdiff.mp hw2).2 (Finset.mem_inter.mp hw1).2
      · exact (ST.hdisj ha).mono_right Finset.sdiff_subset
    · intro huv
      have hab : a ≠ b := fun h => huv (by rw [h])
      simp only [P', Fin.lastCases_castSucc]
      by_cases ha : a = i₀ <;> by_cases hb : b = i₀
      · exact absurd (ha.trans hb.symm) hab
      · simp only [ha, hb, ite_true, ite_false]
        exact (ST.hdisj (ha ▸ hab)).mono_left Finset.inter_subset_left
      · simp only [ha, hb, ite_true, ite_false]
        exact (ST.hdisj (hb ▸ hab)).mono_right Finset.inter_subset_left
      · simp only [ha, hb, ite_false]
        exact ST.hdisj hab
  · intro v
    obtain ⟨a, ha⟩ := ST.hcover v
    by_cases hai : a = i₀
    · by_cases hvX : v ∈ X
      · exact ⟨a.castSucc, by simp [P', hai, hai ▸ ha, hvX]⟩
      · exact ⟨Fin.last k, by simp [P', hai ▸ ha, hvX]⟩
    · exact ⟨a.castSucc, by simp [P', hai, ha]⟩
  · intro u v huv
    by_cases hnew : s(u, v) = s(i₀.castSucc, Fin.last k)
    · have hside_eq : ∀ w : Fin (k + 1),
          (T'.deleteEdges {s(u, v)}).Reachable u w ↔ inX w = inX u := by
        intro w
        refine ⟨fun hr => (reachable_of_color inX (fun x y hxy => by
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
          exact hinX_eq x y hxy.1 (hnew ▸ hxy.2)) hr).symm, fun hcol => ?_⟩
        rcases tree_deleteEdge_partition hT'_tree huv w with h1 | h2
        · exact h1
        · have h2c := reachable_of_color inX (fun x y hxy => by
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy
            exact hinX_eq x y hxy.1 (hnew ▸ hxy.2)) h2
          rcases Sym2.eq_iff.mp hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [inX] at hcol h2c <;>
            simp_all
      have hbiUnion_X : (Finset.univ.filter fun w => inX w = true).biUnion P' = X := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro ⟨w, hw, hzw⟩
          refine Fin.lastCases (fun hw _ => ?_) (fun a ha hza => ?_) w hw hzw
          · simp [inX] at hw
          · simp only [inX, Fin.lastCases_castSucc] at ha
            simp only [P', Fin.lastCases_castSucc] at hza
            by_cases hai : a = i₀
            · subst hai; simp only [ite_true] at hza; exact (Finset.mem_inter.mp hza).2
            · simp only [hai, ite_false, decide_eq_true_eq] at ha
              simp only [hai, ite_false] at hza
              obtain ⟨j, hjN, haj, hsj⟩ := ha
              have hsub : U j ⊆ X := of_decide_eq_true hsj
              exact hsub (Finset.mem_biUnion.mpr ⟨a, haj, hza⟩)
        · intro hzX
          obtain ⟨a, hza⟩ := ST.hcover z
          by_cases hai : a = i₀
          · exact ⟨a.castSucc, by simp [inX, hai], by simp [P', hai, hai ▸ hza, hzX]⟩
          · obtain ⟨j, ⟨hjN, haj⟩, _⟩ := hother_unique a hai
            have hzUj : z ∈ U j := Finset.mem_biUnion.mpr ⟨a, haj, hza⟩
            have hsub : U j ⊆ X := by
              rcases hX_sep j hjN with h1 | h2
              · exact h1
              · exact absurd hzX (Finset.disjoint_left.mp h2 hzUj)
            refine ⟨a.castSucc, ?_, by simp [P', hai, hza]⟩
            simp only [inX, Fin.lastCases_castSucc, hai, ite_false, decide_eq_true_eq]
            exact ⟨j, hjN, haj, decide_eq_true hsub⟩
      rcases Sym2.eq_iff.mp hnew with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · refine ⟨s, t, ?_⟩
        have hfilt : (Finset.univ.filter fun w =>
            (T'.deleteEdges {s(i₀.castSucc, Fin.last k)}).Reachable i₀.castSucc w).biUnion P' =
            X := by
          rw [← hbiUnion_X]; congr 1; ext w; simp [hside_eq w, inX]
        rw [hfilt]; exact hX_min
      · refine ⟨t, s, ?_⟩
        have hfilt : (Finset.univ.filter fun w =>
            (T'.deleteEdges {s(Fin.last k, i₀.castSucc)}).Reachable (Fin.last k) w).biUnion P' =
            Finset.univ \ X := by
          ext z
          simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_sdiff, hside_eq, inX, Fin.lastCases_last]
          constructor
          · rintro ⟨w, hw, hzw⟩ hzX
            rw [← hbiUnion_X] at hzX
            obtain ⟨w', hw', hzw'⟩ := Finset.mem_biUnion.mp hzX
            have hw'_t : inX w' = true := (Finset.mem_filter.mp hw').2
            have hne_w : w ≠ w' := by
              rintro rfl
              change inX w = false at hw
              rw [hw'_t] at hw
              cases hw
            have hdisj_P' : Disjoint (P' w) (P' w') := by
              -- Use disjointness of P' proved directly
              refine Fin.lastCases ?_ (fun a => ?_) w hne_w <;>
                refine Fin.lastCases ?_ (fun b => ?_) w'
              · intro h; exact absurd rfl h
              · intro _; simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
                split_ifs with hb
                · subst hb; exact Finset.disjoint_left.mpr fun z h1 h2 =>
                    (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
                · exact (ST.hdisj (Ne.symm hb)).mono_left Finset.sdiff_subset
              · intro _; simp only [P', Fin.lastCases_last, Fin.lastCases_castSucc]
                split_ifs with ha
                · subst ha; exact Finset.disjoint_left.mpr fun z h1 h2 =>
                    (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).2
                · exact (ST.hdisj ha).mono_right Finset.sdiff_subset
              · intro h; have hab : a ≠ b := fun h' => h (by rw [h'])
                simp only [P', Fin.lastCases_castSucc]
                by_cases ha : a = i₀ <;> by_cases hb : b = i₀
                · exact absurd (ha.trans hb.symm) hab
                · simp only [ha, hb, ite_true, ite_false]
                  exact (ST.hdisj (ha ▸ hab)).mono_left Finset.inter_subset_left
                · simp only [ha, hb, ite_true, ite_false]
                  exact (ST.hdisj (hb ▸ hab)).mono_right Finset.inter_subset_left
                · simp only [ha, hb, ite_false]
                  exact ST.hdisj hab
            exact Finset.disjoint_left.mp hdisj_P' hzw hzw'
          · intro hzX
            obtain ⟨a, hza⟩ := ST.hcover z
            by_cases hai : a = i₀
            · exact ⟨Fin.last k, by simp, by simp [P', hai ▸ hza, hzX]⟩
            · obtain ⟨j, ⟨hjN, haj⟩, hjuniq⟩ := hother_unique a hai
              have hzUj : z ∈ U j := Finset.mem_biUnion.mpr ⟨a, haj, hza⟩
              have hdis : Disjoint (U j) X := by
                rcases hX_sep j hjN with h1 | h2
                · exact absurd (h1 hzUj) hzX
                · exact h2
              have hnot_sub : ¬ (U j ⊆ X) := fun hsub =>
                Finset.disjoint_left.mp hdis hzUj (hsub hzUj)
              refine ⟨a.castSucc, ?_, by simp [P', hai, hza]⟩
              simp only [Fin.lastCases_castSucc, hai, ite_false, decide_eq_false_iff_not,
                not_exists, not_and]
              intro j' hj'N hj'a hsj'
              have heq := hjuniq j' ⟨hj'N, hj'a⟩
              subst heq
              exact hnot_sub (of_decide_eq_true hsj')
        rw [hfilt]
        refine ⟨by simp [htX], by simp [hsX], fun W hw1 hw2 => ?_⟩
        rw [cutWeight_compl]
        have hcomp := hX_min.2.2 (Finset.univ \ W) (by simp [hw2]) (by simp [hw1])
        rwa [cutWeight_compl] at hcomp
    · have hp_adj : ST.T.Adj (π u) (π v) := hpi_adj u v huv hnew
      obtain ⟨x, y, hxy⟩ := ST.hcut (π u) (π v) hp_adj
      refine ⟨x, y, ?_⟩
      have hreach_iff : ∀ w : Fin (k + 1),
          (T'.deleteEdges {s(u, v)}).Reachable u w ↔
            (ST.T.deleteEdges {s(π u, π v)}).Reachable (π u) (π w) := by
        intro w
        let col : Fin (k + 1) → Bool := fun z =>
          decide ((ST.T.deleteEdges {s(π u, π v)}).Reachable (π u) (π z))
        have hcol_inv : ∀ x y : Fin (k + 1), (T'.deleteEdges {s(u, v)}).Adj x y →
            col x = col y := by
          intro x y hxy_del
          simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at hxy_del
          by_cases hxy_new : s(x, y) = s(i₀.castSucc, Fin.last k)
          · rcases Sym2.eq_iff.mp hxy_new with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              simp [col, hpi_cast, hpi_last]
          · have hxy_pi : ST.T.Adj (π x) (π y) := hpi_adj x y hxy_del.1 hxy_new
            have hxy_ne : s(π x, π y) ≠ s(π u, π v) := by
              intro heq
              apply hxy_del.2
              have hside_eq : ∀ a : Fin k, a ≠ i₀ → ∀ z : Fin (k + 1),
                  π z = a → z = a.castSucc := by
                intro a ha z hz
                refine Fin.lastCases ?_ (fun b hb => ?_) z hz
                · rw [hpi_last]; intro h; exact absurd h.symm ha
                · rw [hpi_cast] at hb; rw [hb]
              have hunique_i0 : ∀ j : Fin k, ST.T.Adj i₀ j → ∀ z : Fin (k + 1),
                  T'.Adj z j.castSucc → π z = i₀ →
                  z = if sideX j = true then i₀.castSucc else Fin.last k := by
                intro j hj_adj z hz hz_pi
                rcases hz with ⟨rfl, h2⟩ | ⟨rfl, h2⟩ | ⟨a, b, ha, _, _, rfl, h2⟩ |
                  ⟨j', _, hsj', ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩ | ⟨j', _, hsj', ⟨rfl, h2⟩ | ⟨rfl, h2⟩⟩
                · exact absurd h2 (Fin.castSucc_ne_last j)
                · exact absurd (Fin.castSucc_inj.mp h2).symm hj_adj.ne
                · exact absurd (by simpa [hpi_cast] using hz_pi) ha
                · rw [Fin.castSucc_inj.mp h2, hsj']; rfl
                · exact absurd (Fin.castSucc_inj.mp h2).symm hj_adj.ne
                · rw [Fin.castSucc_inj.mp h2, hsj']; rfl
                · exact absurd h2 (Fin.castSucc_ne_last j)
              rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · by_cases hu0 : π u = i₀
                · have hv0 : π v ≠ i₀ := fun h => hp_adj.ne (hu0.trans h.symm)
                  have hy2 : y = (π v).castSucc := hside_eq (π v) hv0 y h2
                  have hv_eq : v = (π v).castSucc := hside_eq (π v) hv0 v rfl
                  have hx1 := hunique_i0 (π v) (hu0 ▸ hp_adj) x (hy2 ▸ hxy_del.1) (h1.trans hu0)
                  have hu_eq := hunique_i0 (π v) (hu0 ▸ hp_adj) u (hv_eq ▸ huv) hu0
                  rw [hx1, ← hu_eq, hy2, ← hv_eq]
                · by_cases hv0 : π v = i₀
                  · have hx1 : x = (π u).castSucc := hside_eq (π u) hu0 x h1
                    have hu_eq : u = (π u).castSucc := hside_eq (π u) hu0 u rfl
                    have hy2 := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) y
                      (hx1 ▸ hxy_del.1.symm) (h2.trans hv0)
                    have hv_eq := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) v
                      (hu_eq ▸ huv.symm) hv0
                    rw [hx1, ← hu_eq, hy2, ← hv_eq]
                  · rw [hside_eq (π u) hu0 x h1, ← hside_eq (π u) hu0 u rfl,
                      hside_eq (π v) hv0 y h2, ← hside_eq (π v) hv0 v rfl]
              · by_cases hu0 : π u = i₀
                · have hv0 : π v ≠ i₀ := fun h => hp_adj.ne (hu0.trans h.symm)
                  have hx1 : x = (π v).castSucc := hside_eq (π v) hv0 x h1
                  have hv_eq : v = (π v).castSucc := hside_eq (π v) hv0 v rfl
                  have hy2 := hunique_i0 (π v) (hu0 ▸ hp_adj) y
                    (hx1 ▸ hxy_del.1.symm) (h2.trans hu0)
                  have hu_eq := hunique_i0 (π v) (hu0 ▸ hp_adj) u (hv_eq ▸ huv) hu0
                  rw [hx1, ← hv_eq, hy2, ← hu_eq, Sym2.eq_swap]
                · by_cases hv0 : π v = i₀
                  · have hy2 : y = (π u).castSucc := hside_eq (π u) hu0 y h2
                    have hu_eq : u = (π u).castSucc := hside_eq (π u) hu0 u rfl
                    have hx1 := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) x
                      (hy2 ▸ hxy_del.1) (h1.trans hv0)
                    have hv_eq := hunique_i0 (π u) (hv0 ▸ hp_adj.symm) v
                      (hu_eq ▸ huv.symm) hv0
                    rw [hx1, ← hv_eq, hy2, ← hu_eq, Sym2.eq_swap]
                  · rw [hside_eq (π v) hv0 x h1, ← hside_eq (π v) hv0 v rfl,
                      hside_eq (π u) hu0 y h2, ← hside_eq (π u) hu0 u rfl, Sym2.eq_swap]
            have hdel : (ST.T.deleteEdges {s(π u, π v)}).Adj (π x) (π y) := by
              simp [SimpleGraph.deleteEdges_adj, hxy_pi, hxy_ne]
            simp only [col]
            exact decide_eq_decide.mpr
              ⟨fun h => h.trans hdel.reachable, fun h => h.trans hdel.symm.reachable⟩
        constructor
        · intro hr
          have hc := reachable_of_color col hcol_inv hr
          simp only [col, SimpleGraph.Reachable.refl, decide_true] at hc
          exact of_decide_eq_true hc.symm
        · intro hr
          rcases tree_deleteEdge_partition hT'_tree huv w with h1 | h2
          · exact h1
          · have hc := reachable_of_color col hcol_inv h2
            have hbr := SimpleGraph.isBridge_iff.mp
              ((SimpleGraph.isAcyclic_iff_forall_isBridge.mp ST.hT.isAcyclic)
                (show s(π u, π v) ∈ ST.T.edgeSet from hp_adj))
            simp only [col, hr, decide_true, decide_eq_true_eq] at hc
            exact absurd hc hbr
      have hsame :
          (Finset.univ.filter fun w => (T'.deleteEdges {s(u, v)}).Reachable u w).biUnion P' =
            (Finset.univ.filter fun c =>
              (ST.T.deleteEdges {s(π u, π v)}).Reachable (π u) c).biUnion ST.P := by
        ext z
        simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and, hreach_iff]
        constructor
        · rintro ⟨w, hw, hzw⟩
          refine ⟨π w, hw, ?_⟩
          refine Fin.lastCases (fun hza => ?_) (fun a hza => ?_) w hzw
          · simp only [P', Fin.lastCases_last] at hza
            rw [hpi_last]; exact Finset.sdiff_subset hza
          · rw [hpi_cast]
            simp only [P', Fin.lastCases_castSucc] at hza
            split_ifs at hza with ha
            · subst ha; exact Finset.inter_subset_left hza
            · exact hza
        · rintro ⟨a, ha, hza⟩
          by_cases hai : a = i₀
          · by_cases hzX : z ∈ X
            · exact ⟨a.castSucc, by rwa [hpi_cast], by simp [P', hai, hai ▸ hza, hzX]⟩
            · exact ⟨Fin.last k, by rwa [hpi_last, ← hai], by simp [P', hai ▸ hza, hzX]⟩
          · exact ⟨a.castSucc, by rwa [hpi_cast], by simp [P', hai, hza]⟩
      rw [hsame]
      convert hxy

private lemma exists_gomoryHu_tree (G : SimpleGraph V) [DecidableRel G.Adj] [Nonempty V] :
    ∃ T : SimpleGraph V, T.IsTree ∧ ∀ a b : V, T.Adj a b →
      ∃ x y : V, IsMinCut G x y
        (@Finset.filter _ (fun c => (T.deleteEdges {s(a, b)}).Reachable a c)
          (Classical.decPred _) Finset.univ) := by
  classical
  have hbuild : ∀ d : ℕ, ∀ k : ℕ, k + d = Fintype.card V → SuperTree G k →
      Nonempty (SuperTree G (Fintype.card V)) := by
    intro d
    induction d with
    | zero =>
      intro k hk ST
      obtain rfl : k = Fintype.card V := by omega
      exact ⟨ST⟩
    | succ d ih =>
      intro k hk ST
      have hcard_sum : ∑ i : Fin k, (ST.P i).card = Fintype.card V := by
        have hbiU : Finset.univ.biUnion ST.P = Finset.univ := by
          ext v; simp [ST.hcover v]
        calc ∑ i : Fin k, (ST.P i).card
            = (Finset.univ.biUnion ST.P).card :=
              (Finset.card_biUnion (fun i _ j _ hij => ST.hdisj hij)).symm
          _ = (Finset.univ : Finset V).card := by rw [hbiU]
          _ = Fintype.card V := Finset.card_univ
      have hex : ∃ i₀ : Fin k, 2 ≤ (ST.P i₀).card := by
        by_contra hall
        push Not at hall
        have hle : ∑ i : Fin k, (ST.P i).card ≤ ∑ _i : Fin k, 1 :=
          Finset.sum_le_sum fun i _ => by have := hall i; omega
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
          mul_one] at hle
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      obtain ⟨ST'⟩ := superTree_step G ST i₀ hi₀
      exact ih (k + 1) (by omega) ST'
  have hpos : 1 ≤ Fintype.card V := Fintype.card_pos
  obtain ⟨ST⟩ := hbuild (Fintype.card V - 1) 1 (by omega) (superTree_base G)
  have hcard1 : ∀ i : Fin (Fintype.card V), (ST.P i).card = 1 := by
    have hcard_sum : ∑ i : Fin (Fintype.card V), (ST.P i).card = Fintype.card V := by
      have hbiU : Finset.univ.biUnion ST.P = Finset.univ := by
        ext v; simp [ST.hcover v]
      calc ∑ i : Fin (Fintype.card V), (ST.P i).card
          = (Finset.univ.biUnion ST.P).card :=
            (Finset.card_biUnion (fun i _ j _ hij => ST.hdisj hij)).symm
        _ = (Finset.univ : Finset V).card := by rw [hbiU]
        _ = Fintype.card V := Finset.card_univ
    have hge1 : ∀ i, 1 ≤ (ST.P i).card := fun i => Finset.card_pos.mpr (ST.hnonempty i)
    intro i
    by_contra hne1
    have hgt1 : 2 ≤ (ST.P i).card := by have := hge1 i; omega
    have hsum_gt : Fintype.card V < ∑ j : Fin (Fintype.card V), (ST.P j).card := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
      have hrest : Fintype.card V - 1 ≤ ∑ j ∈ Finset.univ.erase i, (ST.P j).card := by
        calc Fintype.card V - 1 = ∑ _j ∈ Finset.univ.erase i, 1 := by simp
          _ ≤ ∑ j ∈ Finset.univ.erase i, (ST.P j).card :=
            Finset.sum_le_sum fun j _ => hge1 j
      omega
    omega
  choose f hf using fun i => Finset.card_eq_one.mp (hcard1 i)
  have hf_inj : Function.Injective f := by
    intro i j hij
    by_contra hne
    have h1 : f i ∈ ST.P i := by rw [hf i]; simp
    have h2 : f i ∈ ST.P j := by rw [hij, hf j]; simp
    exact Finset.disjoint_left.mp (ST.hdisj hne) h1 h2
  have hf_surj : Function.Surjective f := by
    intro v
    obtain ⟨i, hv⟩ := ST.hcover v
    rw [hf i, Finset.mem_singleton] at hv
    exact ⟨i, hv.symm⟩
  let e : Fin (Fintype.card V) ≃ V := Equiv.ofBijective f ⟨hf_inj, hf_surj⟩
  have he_apply : ∀ i, e i = f i := fun _ => rfl
  let T : SimpleGraph V := ST.T.map e.toEmbedding
  let hiso : ST.T ≃g T := SimpleGraph.Iso.map e ST.T
  have hiso_apply : ∀ i, hiso i = e i := fun _ => rfl
  refine ⟨T, (SimpleGraph.Iso.isTree_iff hiso).mp ST.hT, ?_⟩
  intro a b hab
  have hab' : ST.T.Adj (e.symm a) (e.symm b) := by
    rw [← hiso.map_rel_iff]
    simpa [hiso_apply] using hab
  obtain ⟨x, y, hxy⟩ := ST.hcut (e.symm a) (e.symm b) hab'
  refine ⟨x, y, ?_⟩
  have hEq : (@Finset.filter _ (fun c => (T.deleteEdges {s(a, b)}).Reachable a c)
        (Classical.decPred _) Finset.univ) =
      (@Finset.filter _ (fun c =>
        (ST.T.deleteEdges {s(e.symm a, e.symm b)}).Reachable (e.symm a) c)
        (Classical.decPred _) Finset.univ).biUnion ST.P := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion]
    have hv_mem : ∀ i, v ∈ ST.P i ↔ i = e.symm v := fun i => by
      rw [hf i, Finset.mem_singleton]
      exact ⟨fun h => e.injective (by rw [he_apply, ← h, e.apply_symm_apply]),
        fun h => by rw [h, ← he_apply, e.apply_symm_apply]⟩
    constructor
    · intro hr
      refine ⟨e.symm v, ?_, (hv_mem (e.symm v)).mpr rfl⟩
      obtain ⟨p⟩ := hr
      let hom : (T.deleteEdges {s(a, b)}) →g (ST.T.deleteEdges {s(e.symm a, e.symm b)}) :=
        { toFun := e.symm
          map_rel' := by
            intro u w huw
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw ⊢
            refine ⟨(hiso.map_rel_iff).mp (by simpa [hiso_apply] using huw.1), fun h => huw.2 ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [e.symm.injective h1, e.symm.injective h2]
            · rw [e.symm.injective h1, e.symm.injective h2, Sym2.eq_swap] }
      exact ⟨p.map hom⟩
    · rintro ⟨i, hi, hvi⟩
      rw [(hv_mem i).mp hvi] at hi
      obtain ⟨p⟩ := hi
      let hom : (ST.T.deleteEdges {s(e.symm a, e.symm b)}) →g (T.deleteEdges {s(a, b)}) :=
        { toFun := e
          map_rel' := by
            intro u w huw
            simp only [SimpleGraph.deleteEdges_adj, Set.mem_singleton_iff] at huw ⊢
            refine ⟨(hiso.map_rel_iff).mpr huw.1, fun h => huw.2 ?_⟩
            rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
            · rw [← e.symm_apply_apply u, h1, ← e.symm_apply_apply w, h2]
            · rw [← e.symm_apply_apply u, h1, ← e.symm_apply_apply w, h2, Sym2.eq_swap] }
      have hp' : (T.deleteEdges {s(a, b)}).Walk (e (e.symm a)) (e (e.symm v)) := p.map hom
      simpa using hp'.reachable
  rw [hEq]
  exact hxy

private lemma double_count_tree (G T : SimpleGraph V) [DecidableRel G.Adj] [DecidableRel T.Adj]
    (hT : T.IsTree) {M : ℕ}
    (hcut : ∀ a b : V, T.Adj a b →
      cutWeight G (Finset.univ.filter fun c => (T.deleteEdges {s(a, b)}).Reachable a c) ≤ M) :
    2 * G.edgeFinset.card ≤ (M + 1) * (Fintype.card V - 1) := by
  classical
  let sep (e : Sym2 V) (u v : V) : Prop := ¬ (T.deleteEdges {e}).Reachable u v
  have hsep_symm : ∀ e u v, sep e u v ↔ sep e v u := fun e u v =>
    not_congr ⟨fun h => h.symm, fun h => h.symm⟩
  have hsep_edge_count : ∀ e ∈ T.edgeFinset,
      (G.edgeFinset.filter fun f =>
        Sym2.lift ⟨fun u v => decide (sep e u v), fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩
          f = true).card ≤ M := by
    intro e he
    rcases e with ⟨a, b⟩
    have hab : T.Adj a b := SimpleGraph.mem_edgeFinset.mp he
    let S := Finset.univ.filter fun c => (T.deleteEdges {s(a, b)}).Reachable a c
    have hS_le : cutWeight G S ≤ M := hcut a b hab
    have hcard_le : (G.edgeFinset.filter fun f =>
        Sym2.lift ⟨fun u v => decide (sep s(a, b) u v),
          fun u v => decide_eq_decide.mpr (hsep_symm s(a, b) u v)⟩ f = true).card ≤
        cutWeight G S := by
      rw [cutWeight_eq_sum_prod]
      let φ : Sym2 V → V × V := fun f =>
        if h : ∃ u v, f = s(u, v) ∧ u ∈ S ∧ v ∉ S then
          (Classical.choose h, Classical.choose (Classical.choose_spec h))
        else (a, b)
      have hmem_cut : ∀ f ∈ G.edgeFinset.filter fun f =>
          Sym2.lift ⟨fun u v => decide (sep s(a, b) u v),
            fun u v => decide_eq_decide.mpr (hsep_symm s(a, b) u v)⟩ f = true,
          ∃ u v, f = s(u, v) ∧ u ∈ S ∧ v ∉ S ∧ G.Adj u v := by
        intro f hf
        have hfG : f ∈ G.edgeFinset := (Finset.mem_filter.mp hf).1
        have hfsep : Sym2.lift ⟨fun u v => decide (sep s(a, b) u v),
            fun u v => decide_eq_decide.mpr (hsep_symm s(a, b) u v)⟩ f = true :=
          (Finset.mem_filter.mp hf).2
        rcases f with ⟨u, v⟩
        have huvG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hfG
        have hsep_uv : ¬ (T.deleteEdges {s(a, b)}).Reachable u v := by simpa [sep] using hfsep
        rcases tree_deleteEdge_partition hT hab u with huA | huB
        · rcases tree_deleteEdge_partition hT hab v with hvA | hvB
          · exact absurd (huA.symm.trans hvA) hsep_uv
          · refine ⟨u, v, rfl, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huA⟩, ?_, huvG⟩
            intro hvS
            exact hsep_uv (huA.symm.trans (Finset.mem_filter.mp hvS).2)
        · rcases tree_deleteEdge_partition hT hab v with hvA | hvB
          · refine ⟨v, u, Sym2.eq_swap, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvA⟩, ?_,
              huvG.symm⟩
            intro huS
            exact hsep_uv ((Finset.mem_filter.mp huS).2.symm.trans hvA)
          · exact absurd (huB.symm.trans hvB) hsep_uv
      have hcard_prod : (Finset.univ.filter fun p : V × V =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card =
          ∑ p : V × V, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn φ ?_ ?_
      · intro f hf
        obtain ⟨u, v, heq, hu, hv, huv⟩ := hmem_cut f hf
        have hex : ∃ u v, f = s(u, v) ∧ u ∈ S ∧ v ∉ S := ⟨u, v, heq, hu, hv⟩
        have hspec := Classical.choose_spec (Classical.choose_spec hex)
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, φ, hex,
          ↓reduceDIte]
        refine ⟨hspec.2.1, hspec.2.2, ?_⟩
        have hfG : f ∈ G.edgeFinset := (Finset.mem_filter.mp hf).1
        rw [hspec.1] at hfG
        exact SimpleGraph.mem_edgeFinset.mp hfG
      · intro f1 hf1 f2 hf2 heq_phi
        obtain ⟨u1, v1, h1, hu1, hv1, _⟩ := hmem_cut f1 hf1
        obtain ⟨u2, v2, h2, hu2, hv2, _⟩ := hmem_cut f2 hf2
        have hex1 : ∃ u v, f1 = s(u, v) ∧ u ∈ S ∧ v ∉ S := ⟨u1, v1, h1, hu1, hv1⟩
        have hex2 : ∃ u v, f2 = s(u, v) ∧ u ∈ S ∧ v ∉ S := ⟨u2, v2, h2, hu2, hv2⟩
        simp only [φ, hex1, hex2, ↓reduceDIte, Prod.mk.injEq] at heq_phi
        have hs1 := (Classical.choose_spec (Classical.choose_spec hex1)).1
        have hs2 := (Classical.choose_spec (Classical.choose_spec hex2)).1
        calc f1 = s(Classical.choose hex1, Classical.choose (Classical.choose_spec hex1)) := hs1
          _ = s(Classical.choose hex2, Classical.choose (Classical.choose_spec hex2)) :=
              congrArg₂ (fun x y => s(x, y)) heq_phi.1 heq_phi.2
          _ = f2 := hs2.symm
    exact hcard_le.trans hS_le
  have hsep_path_ge : ∀ f ∈ G.edgeFinset,
      (if f ∈ T.edgeFinset then 1 else 2) ≤
      (T.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (sep e u v),
          fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ f = true).card := by
    intro f hf
    rcases f with ⟨u, v⟩
    have huvG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp hf
    obtain ⟨p, hp⟩ := (hT.existsUnique_path u v).exists
    have hsub_T : p.edges.toFinset ⊆ T.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (sep e u v),
          fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ s(u, v) = true := by
      intro e he
      rw [List.mem_toFinset] at he
      refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr
        (SimpleGraph.Walk.edges_subset_edgeSet p he), ?_⟩
      simp only [Sym2.lift_mk, decide_eq_true_eq, sep]
      intro ⟨q⟩
      let q' := (q.map (SimpleGraph.Hom.ofLE (SimpleGraph.deleteEdges_le _))).toPath
      have hq'_eq : q'.1 = p := by
        have := (hT.isAcyclic.subsingleton_path u v).elim q' ⟨p, hp⟩
        exact congrArg Subtype.val this
      have he_in_q' : e ∈ q'.1.edges := hq'_eq ▸ he
      have he_in_map := SimpleGraph.Walk.edges_toPath_subset_edges _ he_in_q'
      rw [SimpleGraph.Walk.edges_map] at he_in_map
      obtain ⟨e', he', heq'⟩ := List.mem_map.mp he_in_map
      have hmem_del := SimpleGraph.Walk.edges_subset_edgeSet q he'
      have heq_e : e' = e := by simpa using heq'
      rw [heq_e] at hmem_del
      simp at hmem_del
    have hcard_p : p.length ≤ (T.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (sep e u v),
          fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ s(u, v) = true).card := by
      calc p.length = p.edges.length := (SimpleGraph.Walk.length_edges p).symm
        _ = p.edges.toFinset.card := (List.toFinset_card_of_nodup hp.edges_nodup).symm
        _ ≤ _ := Finset.card_le_card hsub_T
    split_ifs with hfT
    · cases p with
      | nil => exact absurd rfl huvG.ne
      | cons _ _ => exact (Nat.succ_le_succ (Nat.zero_le _)).trans hcard_p
    · have hlen2 : 2 ≤ p.length := by
        cases p with
        | nil => exact absurd rfl huvG.ne
        | cons h1 q =>
          cases q with
          | nil => exact absurd (SimpleGraph.mem_edgeFinset.mpr h1) hfT
          | cons _ _ => simp
      exact hlen2.trans hcard_p
  have hsum_eq :
      ∑ f ∈ G.edgeFinset, (T.edgeFinset.filter fun e =>
        Sym2.lift ⟨fun u v => decide (sep e u v),
          fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ f = true).card =
      ∑ e ∈ T.edgeFinset, (G.edgeFinset.filter fun f =>
        Sym2.lift ⟨fun u v => decide (sep e u v),
          fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ f = true).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlhs : 2 * G.edgeFinset.card - T.edgeFinset.card ≤
      ∑ f ∈ G.edgeFinset, (if f ∈ T.edgeFinset then 1 else 2) := by
    have hsplit : ∑ f ∈ G.edgeFinset, (if f ∈ T.edgeFinset then 1 else 2) +
        (G.edgeFinset ∩ T.edgeFinset).card = 2 * G.edgeFinset.card := by
      have h1 : (G.edgeFinset ∩ T.edgeFinset).card =
          ∑ f ∈ G.edgeFinset, if f ∈ T.edgeFinset then 1 else 0 := by
        rw [← Finset.card_filter]
        congr 1
      rw [h1, ← Finset.sum_add_distrib]
      trans ∑ _f ∈ G.edgeFinset, 2
      · refine Finset.sum_congr rfl fun f _ => by split_ifs <;> rfl
      · simp [mul_comm]
    have hcap : (G.edgeFinset ∩ T.edgeFinset).card ≤ T.edgeFinset.card :=
      Finset.card_le_card Finset.inter_subset_right
    omega
  have hmid : ∑ f ∈ G.edgeFinset, (if f ∈ T.edgeFinset then 1 else 2) ≤
      M * T.edgeFinset.card := by
    calc ∑ f ∈ G.edgeFinset, (if f ∈ T.edgeFinset then 1 else 2)
        ≤ ∑ f ∈ G.edgeFinset, (T.edgeFinset.filter fun e =>
            Sym2.lift ⟨fun u v => decide (sep e u v),
              fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ f = true).card :=
          Finset.sum_le_sum hsep_path_ge
      _ = ∑ e ∈ T.edgeFinset, (G.edgeFinset.filter fun f =>
            Sym2.lift ⟨fun u v => decide (sep e u v),
              fun u v => decide_eq_decide.mpr (hsep_symm e u v)⟩ f = true).card := hsum_eq
      _ ≤ ∑ _e ∈ T.edgeFinset, M := Finset.sum_le_sum hsep_edge_count
      _ = M * T.edgeFinset.card := by simp [mul_comm]
  have hT_card : T.edgeFinset.card = Fintype.card V - 1 := by
    have h := hT.card_edgeFinset
    omega
  rw [hT_card] at hlhs hmid
  have hcomb : 2 * G.edgeFinset.card ≤ M * (Fintype.card V - 1) + (Fintype.card V - 1) := by omega
  nlinarith

end MaderEdgeDisjoint

/--
Resolved true (edge-disjoint reading): Mader proved that a graph on `N` vertices with more than
`(m/2)(N - 1) - (e_0 + ⋯ + e_{m-2})/2` edges, `e_r` the number of vertices of degree at most `r`,
has two vertices joined by `m` edge-disjoint paths; erdosproblems.com/915 records that this confirms
the conjecture (`ℓ_m(N) = ⌊m(N - 1)/2⌋ + 1`). Source: T. F. Bloom, Erdős Problems, Problem #915,
https://www.erdosproblems.com/915 (status SOLVED); resolution: W. Mader, Ein Extremalproblem des
Zusammenhangs von Graphen, Math. Z. (1973), 223-231; J. L. Leonard, On a conjecture of Bollobás and
Erdős, Period. Math. Hungar. (1973), 281-284, erdosproblems.com/915: Mader proved that a graph on n
vertices with more than (m/2)(n - 1) - (e_0(G)+⋯+e_{m-2}(G))/2 edges has two vertices joined by m
edge-disjoint paths, 'this confirms (and is stronger than) the conjecture'; Leonard disproved the
vertex-disjoint conjecture for m = 5 with an explicit counterexample with 57 vertices and 141 edges,
and Mader disproved it for all m ≥ 6, https://www.erdosproblems.com/915.
-/
public theorem edgeDisjointPathsFromEdgeCount_holds : edgeDisjointPathsFromEdgeCount := by
  classical
  intro m n hm hn G hcard
  by_contra hno
  push Not at hno
  have hcut_all : ∀ x y : Fin (1 + n * (m - 1)), x ≠ y →
      ∃ S : Finset (Fin (1 + n * (m - 1))), x ∈ S ∧ y ∉ S ∧ cutWeight G S ≤ m - 1 := by
    intro x y hxy
    obtain ⟨k, paths, C, hdisj, hcutC, hCk⟩ :=
      MathlibExt.Combinatorics.SimpleGraph.MengerEdgeWanted.menger_edge_max_min (G := G) x y hxy
    have hk_lt : k < m := by
      by_contra hge
      have hm_le : m ≤ k := Nat.le_of_not_lt hge
      let P : Fin m → G.Walk x y := fun i => (paths ⟨i.val, by omega⟩).val
      have hP_path : ∀ i, (P i).IsPath := fun i => (paths ⟨i.val, by omega⟩).property
      have hP_disj : Pairwise fun i j => List.Disjoint (P i).edges (P j).edges := by
        intro i j hij e hei hej
        exact hdisj ⟨i.val, by omega⟩ ⟨j.val, by omega⟩
          (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))) e hei hej
      exact hno x y hxy P hP_path hP_disj
    let S := Finset.univ.filter fun c => (G.deleteEdges (↑C : Set (Sym2 _))).Reachable x c
    refine ⟨S, Finset.mem_filter.mpr ⟨Finset.mem_univ _, SimpleGraph.Reachable.refl _⟩,
      fun hy => hcutC.2 (Finset.mem_filter.mp hy).2, ?_⟩
    have hcw_le : cutWeight G S ≤ C.card := by
      rw [cutWeight_eq_sum_prod]
      have hcard_prod : (Finset.univ.filter fun p : _ × _ =>
          p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2).card =
          ∑ p : _ × _, if p.1 ∈ S ∧ p.2 ∉ S ∧ G.Adj p.1 p.2 then 1 else 0 := by
        rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      rw [← hcard_prod]
      refine Finset.card_le_card_of_injOn (fun p => s(p.1, p.2)) ?_ ?_
      · intro ⟨u, v⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        by_contra hnotC
        have hadj_del : (G.deleteEdges (↑C : Set (Sym2 _))).Adj u v := by
          simp [SimpleGraph.deleteEdges_adj, hp.2.2, hnotC]
        exact hp.2.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp.1).2.trans hadj_del.reachable⟩)
      · intro ⟨u1, v1⟩ h1 ⟨u2, v2⟩ h2 heq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact absurd h1.1 h2.2.1
    omega
  have hneV : Nonempty (Fin (1 + n * (m - 1))) := ⟨⟨0, by omega⟩⟩
  obtain ⟨T, hT, hTcut⟩ := @exists_gomoryHu_tree _ _ _ G _ hneV
  have hTcut_le : ∀ a b, T.Adj a b →
      cutWeight G
        (Finset.univ.filter fun c => (T.deleteEdges {s(a, b)}).Reachable a c) ≤ m - 1 := by
    intro a b hab
    obtain ⟨x, y, hx, hy, hmin⟩ := hTcut a b hab
    have hxy : x ≠ y := fun h => hy (h ▸ hx)
    obtain ⟨W, hWx, hWy, hWle⟩ := hcut_all x y hxy
    convert (hmin W hWx hWy).trans hWle
  have hbound := double_count_tree G T hT hTcut_le
  have hE : G.edgeFinset.card = 1 + n * m.choose 2 := by
    rw [← Set.ncard_coe_finset, SimpleGraph.coe_edgeFinset]
    exact hcard
  have hV : Fintype.card (Fin (1 + n * (m - 1))) - 1 = n * (m - 1) := by
    rw [Fintype.card_fin]; omega
  have hchoose : 2 * m.choose 2 = m * (m - 1) := by
    have h := Nat.choose_two_right m
    have hdvd : 2 ∣ m * (m - 1) := by
      rcases Nat.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · exact ⟨k * (k + k - 1), by ring⟩
      · exact ⟨(2 * k + 1) * k, by simp only [Nat.add_sub_cancel]; ring⟩
    rw [h, Nat.mul_div_cancel' hdvd]
  rw [hE, hV, show m - 1 + 1 = m by omega] at hbound
  have hmul : 2 * (1 + n * m.choose 2) = 2 + n * (m * (m - 1)) := by
    rw [mul_add, ← mul_assoc, mul_comm 2 n, mul_assoc, hchoose]
  have hrhs : m * (n * (m - 1)) = n * (m * (m - 1)) := by ring
  omega

section Counterexample

private abbrev K7Edge := { p : Fin 7 × Fin 7 // p.1 < p.2 }
private abbrev V0 := K7Edge ⊕ (Fin 7 × Fin 10)

private def inc (c : Fin 7) (p : K7Edge) : Prop := p.1.1 = c ∨ p.1.2 = c

private instance (c : Fin 7) (p : K7Edge) : Decidable (inc c p) :=
  inferInstanceAs (Decidable (p.1.1 = c ∨ p.1.2 = c))

private def ceAdj : V0 → V0 → Prop
  | Sum.inl p, Sum.inr (c, _) => inc c p
  | Sum.inr (c, _), Sum.inl p => inc c p
  | Sum.inr (c, j), Sum.inr (c', j') => c = c' ∧ j ≠ j'
  | Sum.inl _, Sum.inl _ => False

private instance : DecidableRel ceAdj := fun u v => by
  cases u <;> cases v <;> dsimp only [ceAdj] <;> infer_instance

private def ceGraph : SimpleGraph V0 where
  Adj := ceAdj
  symm := ⟨by
    intro u v h
    cases u <;> cases v
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    intro u h
    cases u
    · exact h
    · exact h.2 rfl⟩

private instance : DecidableRel ceGraph.Adj := inferInstanceAs (DecidableRel ceAdj)

private lemma card_K7Edge : Fintype.card K7Edge = 21 := by decide

private lemma card_inc (c : Fin 7) : (Finset.univ.filter (inc c)).card = 6 := by
  revert c; decide

private lemma card_V0 : Fintype.card V0 = 1 + 6 * (16 - 1) := by
  rw [Fintype.card_sum, card_K7Edge, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma card_ceGraph_edges : ceGraph.edgeFinset.card = 735 := by
  have hdeg : ∀ u : V0, (Finset.univ.filter (ceGraph.Adj u)).card =
      match u with | Sum.inl _ => 20 | Sum.inr _ => 15 := by
    rintro (p | ⟨c, j⟩)
    · have h1 : Finset.univ.filter (ceGraph.Adj (Sum.inl p)) =
          Finset.image Sum.inr (Finset.univ.filter fun q : Fin 7 × Fin 10 => inc q.1 p) := by
        ext (q | ⟨c, j⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            reduceCtorEq, and_false, exists_false]
          change False ↔ False
          exact Iff.rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Sum.inr.injEq, exists_eq_right]
          rfl
      rw [h1, Finset.card_image_of_injective _ Sum.inr_injective]
      have h2 : (Finset.univ.filter fun q : Fin 7 × Fin 10 => inc q.1 p) =
          ({p.1.1, p.1.2} : Finset (Fin 7)) ×ˢ (Finset.univ : Finset (Fin 10)) := by
        ext ⟨c, j⟩; simp [inc, eq_comm]
      rw [h2, Finset.card_product, Finset.card_pair p.2.ne, Finset.card_univ, Fintype.card_fin]
    · have h1 : Finset.univ.filter (ceGraph.Adj (Sum.inr (c, j))) =
          Finset.image Sum.inl (Finset.univ.filter (inc c)) ∪
          Finset.image Sum.inr
            (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j) := by
        ext (q | ⟨c', j'⟩)
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, Sum.inl.injEq, exists_eq_right, reduceCtorEq, and_false,
            exists_false, or_false]
          rfl
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
            Finset.mem_image, reduceCtorEq, and_false, exists_false, false_or, Sum.inr.injEq,
            exists_eq_right]
          change (c = c' ∧ j ≠ j') ↔ (c' = c ∧ j' ≠ j)
          exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
      have hdisj : Disjoint
          (Finset.image Sum.inl (Finset.univ.filter (inc c)))
          (Finset.image Sum.inr
            (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
        obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
        exact Sum.inl_ne_inr h.symm
      rw [h1, Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ Sum.inl_injective,
        Finset.card_image_of_injective _ Sum.inr_injective]
      have hcl : (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j).card = 9 := by
        have : (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j) =
            ({c} : Finset (Fin 7)) ×ˢ (Finset.univ.erase j) := by
          ext ⟨c', j'⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
            Finset.mem_singleton, Finset.mem_erase, and_true]
        rw [this, Finset.card_product, Finset.card_singleton,
          Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      rw [card_inc c, hcl]
  have hhs := ceGraph.sum_degrees_eq_twice_card_edges
  have hsum : ∑ u : V0, ceGraph.degree u = 21 * 20 + 70 * 15 := by
    have hdeg_eq : ∀ u : V0, ceGraph.degree u =
        match u with | Sum.inl _ => 20 | Sum.inr _ => 15 := fun u => by
      rw [SimpleGraph.degree, ← hdeg u]
      congr 1; ext v; simp [SimpleGraph.mem_neighborFinset]
    simp only [hdeg_eq, Fintype.sum_sum_type, Finset.sum_const, Finset.card_univ,
      card_K7Edge, Fintype.card_prod, Fintype.card_fin, smul_eq_mul]
  omega

private lemma ceGraph_degree_inr (c : Fin 7) (j : Fin 10) :
    ceGraph.degree (Sum.inr (c, j)) = 15 := by
  rw [SimpleGraph.degree]
  have h1 : ceGraph.neighborFinset (Sum.inr (c, j)) =
      Finset.image Sum.inl (Finset.univ.filter (inc c)) ∪
      Finset.image Sum.inr
        (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j) := by
    ext (q | ⟨c', j'⟩)
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, Sum.inl.injEq, exists_eq_right,
        reduceCtorEq, and_false, exists_false, or_false]
      rfl
    · simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_image,
        Finset.mem_filter, Finset.mem_univ, true_and, reduceCtorEq, and_false, exists_false,
        false_or, Sum.inr.injEq, exists_eq_right]
      change (c = c' ∧ j ≠ j') ↔ (c' = c ∧ j' ≠ j)
      exact ⟨fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩, fun ⟨h1, h2⟩ => ⟨h1.symm, h2.symm⟩⟩
  have hdisj : Disjoint
      (Finset.image Sum.inl (Finset.univ.filter (inc c)))
      (Finset.image Sum.inr
        (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j)) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hx1
    obtain ⟨_, _, h⟩ := Finset.mem_image.mp hx2
    exact Sum.inl_ne_inr h.symm
  rw [h1, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ Sum.inl_injective,
    Finset.card_image_of_injective _ Sum.inr_injective]
  have hcl : (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j).card = 9 := by
    have : (Finset.univ.filter fun q : Fin 7 × Fin 10 => q.1 = c ∧ q.2 ≠ j) =
        ({c} : Finset (Fin 7)) ×ˢ (Finset.univ.erase j) := by
      ext ⟨c', j'⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
        Finset.mem_singleton, Finset.mem_erase, and_true]
    rw [this, Finset.card_product, Finset.card_singleton,
      Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
  rw [card_inc c, hcl]

private lemma walk_exit_clique_aux {u v : V0} (w : ceGraph.Walk u v) :
    ∀ {c : Fin 7} {j : Fin 10} {q : K7Edge},
      u = Sum.inr (c, j) → v = Sum.inl q →
      ∃ r : K7Edge, inc c r ∧ Sum.inl r ∈ w.support := by
  induction w with
  | nil =>
    intro c j q hu hv
    exact absurd (hu.symm.trans hv) Sum.inr_ne_inl
  | @cons u v _ huv w' ih =>
    intro c j q hu hv
    subst hu
    cases v with
    | inl r =>
      exact ⟨r, huv, by simp⟩
    | inr cj' =>
      rcases cj' with ⟨c', j'⟩
      have hc : c = c' := huv.1
      subst hc
      obtain ⟨r, hr, hmem⟩ := ih rfl hv
      exact ⟨r, hr, List.mem_cons_of_mem _ hmem⟩

private lemma walk_exit_clique {c : Fin 7} {j : Fin 10} {q : K7Edge}
    (w : ceGraph.Walk (Sum.inr (c, j)) (Sum.inl q)) :
    ∃ r : K7Edge, inc c r ∧ Sum.inl r ∈ w.support :=
  walk_exit_clique_aux w rfl rfl

private lemma ceGraph_no_16_paths (u v : V0) (huv : u ≠ v)
    (P : Fin 16 → ceGraph.Walk u v) (hpath : ∀ i, (P i).IsPath)
    (hinj : Function.Injective P)
    (hdisj : Pairwise fun i j => SimpleGraph.InternallyDisjoint (P i) (P j)) : False := by
  have hdeg_ge : ∀ (x y : V0), x ≠ y →
      (Q : Fin 16 → ceGraph.Walk x y) → (∀ i, (Q i).IsPath) →
      Function.Injective Q →
      (Pairwise fun i j => SimpleGraph.InternallyDisjoint (Q i) (Q j)) →
      16 ≤ ceGraph.degree x := by
    intro x y hxy Q hQp hQinj hQdisj
    have hfirst : ∀ i : Fin 16, ∃ z ∈ ceGraph.neighborFinset x,
        (∃ hxz : ceGraph.Adj x z, ∃ q : ceGraph.Walk z y, Q i = SimpleGraph.Walk.cons hxz q) := by
      intro i
      cases hQ : Q i with
      | nil => exact absurd rfl hxy
      | @cons _ z _ hxz q =>
        exact ⟨z, (SimpleGraph.mem_neighborFinset ceGraph x z).mpr hxz, hxz, q, rfl⟩
    choose f hf_mem hf_eq using hfirst
    have hf_inj : Function.Injective f := by
      intro i j hij
      by_contra hne
      obtain ⟨hxi, qi, hQi⟩ := hf_eq i
      obtain ⟨hxj, qj, hQj⟩ := hf_eq j
      by_cases hfy : f i = y
      · have hlen1_eq : ∀ {a : V0} (ha : ceGraph.Adj x a) (w : ceGraph.Walk a y)
            (heq : a = y), (SimpleGraph.Walk.cons ha w).IsPath →
            SimpleGraph.Walk.cons ha w =
              SimpleGraph.Walk.cons (heq ▸ ha) SimpleGraph.Walk.nil := by
          rintro _ ha w rfl hp
          cases w with
          | nil => rfl
          | cons _ q' =>
            have hnd := hp.support_nodup
            simp only [SimpleGraph.Walk.support_cons, List.nodup_cons] at hnd
            exact absurd (SimpleGraph.Walk.end_mem_support q') hnd.2.1
        have hEqQ : Q i = Q j := by
          rw [hQi, hQj, hlen1_eq hxi qi hfy (hQi ▸ hQp i),
            hlen1_eq hxj qj (hij ▸ hfy) (hQj ▸ hQp j)]
        exact hne (hQinj hEqQ)
      · have hmem_i : f i ∈ (Q i).support.tail.dropLast := by
          rw [hQi, SimpleGraph.Walk.support_cons, List.tail_cons]
          cases qi with
          | nil => exact absurd rfl hfy
          | cons _ q' =>
            rw [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
            exact List.mem_cons_self
        have hmem_j : f i ∈ (Q j).support.tail.dropLast := by
          rw [hij, hQj, SimpleGraph.Walk.support_cons, List.tail_cons]
          cases qj with
          | nil => exact absurd rfl (hij ▸ hfy)
          | cons _ q' =>
            rw [SimpleGraph.Walk.support_cons,
              List.dropLast_cons_of_ne_nil (SimpleGraph.Walk.support_ne_nil q')]
            exact List.mem_cons_self
        exact List.disjoint_left.mp (hQdisj hne) hmem_i hmem_j
    calc 16 = Fintype.card (Fin 16) := (Fintype.card_fin 16).symm
      _ ≤ (ceGraph.neighborFinset x).card :=
        Finset.card_le_card_of_injOn f (fun i _ => hf_mem i) (fun i _ j _ h => hf_inj h)
      _ = ceGraph.degree x := rfl
  cases u with
  | inr cj =>
    rcases cj with ⟨c, j⟩
    have h16 := hdeg_ge _ _ huv P hpath hinj hdisj
    rw [ceGraph_degree_inr] at h16
    omega
  | inl p =>
    cases v with
    | inr cj =>
      rcases cj with ⟨c, j⟩
      let P' : Fin 16 → ceGraph.Walk (Sum.inr (c, j)) (Sum.inl p) := fun i => (P i).reverse
      have h16 := hdeg_ge _ _ huv.symm P'
        (fun i => (hpath i).reverse)
        (fun i j h => hinj (by simpa [P'] using congrArg SimpleGraph.Walk.reverse h))
        (fun i j hij => by
          have hd := hdisj hij
          intro z hz1 hz2
          simp only [P', SimpleGraph.Walk.support_reverse] at hz1 hz2
          have hrev_tail : ∀ l : List V0, l.reverse.tail = l.dropLast.reverse := by
            intro l
            induction l using List.reverseRecOn with
            | nil => rfl
            | append_singleton l x _ => simp
          have hrev : ∀ l : List V0, l.reverse.tail.dropLast = l.tail.dropLast.reverse := by
            intro l
            cases l with
            | nil => rfl
            | cons a t =>
              cases t with
              | nil => rfl
              | cons b t' =>
                simp only [List.reverse_cons, List.tail_cons]
                rw [List.tail_append_of_ne_nil (by simp), List.dropLast_concat,
                  ← List.reverse_cons, hrev_tail]
          rw [hrev] at hz1 hz2
          exact List.disjoint_left.mp hd (List.mem_reverse.mp hz1) (List.mem_reverse.mp hz2))
      rw [ceGraph_degree_inr] at h16
      omega
    | inl q =>
      have hpq : p ≠ q := fun h => huv (by rw [h])
      have hcut_contradiction : ∀ S : Finset V0, S.card ≤ 15 →
          (∀ i : Fin 16, ∃ z ∈ S, z ∈ (P i).support.tail.dropLast) → False := by
        intro S hS hhit
        choose g hgS hgmem using hhit
        have hg_inj : Function.Injective g := by
          intro i j hij
          by_contra hne
          exact List.disjoint_left.mp (hdisj hne) (hgmem i) (hij ▸ hgmem j)
        have h16 : 16 ≤ S.card := by
          calc 16 = Fintype.card (Fin 16) := (Fintype.card_fin 16).symm
            _ ≤ S.card :=
              Finset.card_le_card_of_injOn g (fun i _ => hgS i) (fun i _ j _ h => hg_inj h)
        omega
      have hmem_internal : ∀ (i : Fin 16) (z : V0),
          z ∈ (P i).support → z ≠ Sum.inl p → z ≠ Sum.inl q →
          z ∈ (P i).support.tail.dropLast := by
        intro i z hz hzp hzq
        cases hPi : P i with
        | nil => exact absurd rfl huv
        | cons h1 w =>
          simp only [SimpleGraph.Walk.support_cons, List.tail_cons]
          rw [hPi, SimpleGraph.Walk.support_cons, List.mem_cons] at hz
          have hzw : z ∈ w.support := hz.resolve_left hzp
          have hlast : w.support.getLast (SimpleGraph.Walk.support_ne_nil w) = Sum.inl q :=
            SimpleGraph.Walk.getLast_support w
          have hsplit := List.dropLast_append_getLast (SimpleGraph.Walk.support_ne_nil w)
          rw [← hsplit, List.mem_append, List.mem_singleton, hlast] at hzw
          exact hzw.resolve_right hzq
      by_cases hshare : ∃ c : Fin 7, inc c p ∧ inc c q
      · obtain ⟨c, hcp, hcq⟩ := hshare
        let c' : Fin 7 := if p.1.1 = c then p.1.2 else p.1.1
        have hc'p : inc c' p := by dsimp only [c', inc]; split_ifs <;> simp
        have hc'_ne_c : c' ≠ c := by
          dsimp only [c']; split_ifs with h
          · rw [← h]; exact p.2.ne.symm
          · exact h
        have hc'_not_q : ¬ inc c' q := by
          intro hq'
          have hEq : p.1 = q.1 := by
            have h12 : p.1.1 < p.1.2 := p.2
            have h34 : q.1.1 < q.1.2 := q.2
            rcases hcp with h1 | h2
            · have hc' : c' = p.1.2 := by simp [c', h1]
              rw [hc'] at hq'
              rcases hcq with h3 | h4 <;> rcases hq' with h5 | h6
              · exact absurd (h1.trans h3.symm) (by omega)
              · exact Prod.ext (h1.trans h3.symm) h6.symm
              · exact absurd (h1.trans h4.symm) (by omega)
              · exact absurd (hc'.trans (h6.symm.trans h4)) hc'_ne_c
            · have hc' : c' = p.1.1 := by simp [c', show p.1.1 ≠ c from by omega]
              rw [hc'] at hq'
              rcases hcq with h3 | h4 <;> rcases hq' with h5 | h6
              · exact absurd (hc'.trans (h5.symm.trans h3)) hc'_ne_c
              · exact absurd (h2.trans h3.symm) (by omega)
              · exact Prod.ext h5.symm (h2.trans h4.symm)
              · exact absurd (hc'.trans (h6.symm.trans h4)) hc'_ne_c
          exact hpq (Subtype.ext hEq)
        let S : Finset V0 :=
          Finset.image (fun j : Fin 10 => Sum.inr (c, j)) Finset.univ ∪
          Finset.image Sum.inl ((Finset.univ.filter (inc c')).erase p)
        have hS_card : S.card ≤ 15 := by
          have h1 : (Finset.image (fun j : Fin 10 => (Sum.inr (c, j) : V0))
              Finset.univ).card ≤ 10 :=
            (Finset.card_image_le).trans (by simp)
          have hp_mem : p ∈ Finset.univ.filter (inc c') :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc'p⟩
          have h2 : (Finset.image (Sum.inl : K7Edge → V0)
              ((Finset.univ.filter (inc c')).erase p)).card ≤ 5 :=
            (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem hp_mem, card_inc c'])
          exact (Finset.card_union_le _ _).trans (by omega)
        refine hcut_contradiction S hS_card fun i => ?_
        cases hPi : P i with
        | nil => exact absurd rfl huv
        | @cons _ v1 _ hv1 w =>
          cases v1 with
          | inl _ => exact absurd hv1 id
          | inr cj =>
            rcases cj with ⟨c1, j1⟩
            have hc1 : c1 = c ∨ c1 = c' := by
              rcases hv1 with h1 | h2
              · dsimp only [c']; split_ifs with h
                · left; exact h1.symm.trans h
                · right; exact h1.symm
              · dsimp only [c']; split_ifs with h
                · right; exact h2.symm
                · left; rcases hcp with hcp1 | hcp2
                  · exact absurd hcp1 h
                  · exact h2.symm.trans hcp2
            rcases hc1 with hEqc | hEqc'
            · subst hEqc
              refine ⟨Sum.inr (c1, j1), Finset.mem_union_left _
                (Finset.mem_image.mpr ⟨j1, Finset.mem_univ _, rfl⟩), ?_⟩
              have hm := hmem_internal i (Sum.inr (c1, j1)) (by rw [hPi]; simp)
                Sum.inr_ne_inl Sum.inr_ne_inl
              rwa [hPi] at hm
            · subst hEqc'
              obtain ⟨r, hrc', hrmem⟩ := walk_exit_clique w
              have hrp : r ≠ p := by
                intro heq
                subst heq
                have hp_nd := (hpath i).support_nodup
                rw [hPi, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
                exact hp_nd.1 hrmem
              have hrq : r ≠ q := fun heq => hc'_not_q (heq ▸ hrc')
              refine ⟨Sum.inl r, Finset.mem_union_right _ (Finset.mem_image.mpr
                ⟨r, Finset.mem_erase.mpr ⟨hrp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrc'⟩⟩,
                  rfl⟩), ?_⟩
              have hm := hmem_internal i (Sum.inl r)
                (by rw [hPi]; exact List.mem_cons_of_mem _ hrmem)
                (fun h => hrp (Sum.inl.inj h)) (fun h => hrq (Sum.inl.inj h))
              rwa [hPi] at hm
      · push Not at hshare
        let S : Finset V0 :=
          Finset.image Sum.inl ((Finset.univ.filter (inc p.1.1)).erase p) ∪
          Finset.image Sum.inl ((Finset.univ.filter (inc p.1.2)).erase p)
        have hS_card : S.card ≤ 15 := by
          have hp1 : p ∈ Finset.univ.filter (inc p.1.1) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl rfl⟩
          have hp2 : p ∈ Finset.univ.filter (inc p.1.2) :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr rfl⟩
          have h1 : (Finset.image (Sum.inl : K7Edge → V0)
              ((Finset.univ.filter (inc p.1.1)).erase p)).card ≤ 5 :=
            (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem hp1, card_inc p.1.1])
          have h2 : (Finset.image (Sum.inl : K7Edge → V0)
              ((Finset.univ.filter (inc p.1.2)).erase p)).card ≤ 5 :=
            (Finset.card_image_le).trans (by rw [Finset.card_erase_of_mem hp2, card_inc p.1.2])
          exact (Finset.card_union_le _ _).trans (by omega)
        refine hcut_contradiction S hS_card fun i => ?_
        cases hPi : P i with
        | nil => exact absurd rfl huv
        | @cons _ v1 _ hv1 w =>
          cases v1 with
          | inl _ => exact absurd hv1 id
          | inr cj =>
            rcases cj with ⟨c1, j1⟩
            obtain ⟨r, hrc1, hrmem⟩ := walk_exit_clique w
            have hrp : r ≠ p := by
              intro heq; subst heq
              have hp_nd := (hpath i).support_nodup
              rw [hPi, SimpleGraph.Walk.support_cons, List.nodup_cons] at hp_nd
              exact hp_nd.1 hrmem
            have hnotq : ¬ inc c1 q := hshare c1 hv1
            have hrq : r ≠ q := fun heq => hnotq (heq ▸ hrc1)
            have hrS : Sum.inl r ∈ S := by
              rcases hv1 with h1 | h2
              · exact Finset.mem_union_left _ (Finset.mem_image.mpr
                  ⟨r, Finset.mem_erase.mpr
                    ⟨hrp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1 ▸ hrc1⟩⟩, rfl⟩)
              · exact Finset.mem_union_right _ (Finset.mem_image.mpr
                  ⟨r, Finset.mem_erase.mpr
                    ⟨hrp, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2 ▸ hrc1⟩⟩, rfl⟩)
            have hm := hmem_internal i (Sum.inl r)
              (by rw [hPi]; exact List.mem_cons_of_mem _ hrmem)
              (fun h => hrp (Sum.inl.inj h)) (fun h => hrq (Sum.inl.inj h))
            exact ⟨Sum.inl r, hrS, by rwa [hPi] at hm⟩

end Counterexample

/--
Resolved false (internally vertex-disjoint reading): Leonard gave a graph with `57 = 1 + 14 · 4`
vertices and `141 = 1 + 14 · C(5, 2)` edges in which no two vertices are joined by `5` internally
disjoint paths (`m = 5`, `n = 14`), and Mader disproved the conjecture for every `m ≥ 6`. Source: T.
F. Bloom, Erdős Problems, Problem #915, https://www.erdosproblems.com/915 (status SOLVED);
resolution: W. Mader, Ein Extremalproblem des Zusammenhangs von Graphen, Math. Z. (1973), 223-231;
J. L. Leonard, On a conjecture of Bollobás and Erdős, Period. Math. Hungar. (1973), 281-284,
erdosproblems.com/915: Mader proved that a graph on n vertices with more than (m/2)(n - 1) -
(e_0(G)+⋯+e_{m-2}(G))/2 edges has two vertices joined by m edge-disjoint paths, 'this confirms (and
is stronger than) the conjecture'; Leonard disproved the vertex-disjoint conjecture for m = 5 with
an explicit counterexample with 57 vertices and 141 edges, and Mader disproved it for all m ≥ 6,
https://www.erdosproblems.com/915.
-/
public theorem internallyDisjointPathsFromEdgeCount_refuted :
    ¬ internallyDisjointPathsFromEdgeCount := by
  classical
  intro hconj
  have hle : 1 + 6 * (16 : ℕ).choose 2 ≤ ceGraph.edgeFinset.card := by
    rw [card_ceGraph_edges]; decide
  obtain ⟨E', hE'_sub, hE'_card⟩ := Finset.exists_subset_card_eq hle
  let G0 : SimpleGraph V0 := SimpleGraph.fromEdgeSet (↑E' : Set (Sym2 V0))
  have hG0_le : G0 ≤ ceGraph := by
    intro u v huv
    rw [SimpleGraph.fromEdgeSet_adj] at huv
    exact SimpleGraph.mem_edgeFinset.mp (hE'_sub huv.1)
  have hG0_edges : G0.edgeSet = (↑E' : Set (Sym2 V0)) := by
    rw [SimpleGraph.edgeSet_fromEdgeSet]
    ext x
    simp only [Set.mem_sdiff, and_iff_left_iff_imp]
    intro hx hdiag
    have hxG : x ∈ ceGraph.edgeSet := SimpleGraph.mem_edgeFinset.mp (hE'_sub hx)
    exact ceGraph.not_isDiag_of_mem_edgeSet hxG hdiag
  let e : V0 ≃ Fin (1 + 6 * (16 - 1)) := Fintype.equivFinOfCardEq card_V0
  let G : SimpleGraph (Fin (1 + 6 * (16 - 1))) := G0.map e.toEmbedding
  let hiso : G0 ≃g G := SimpleGraph.Iso.map e G0
  have hG_ncard : G.edgeSet.ncard = 1 + 6 * (16 : ℕ).choose 2 := by
    have hbij : G.edgeSet = (Sym2.map e) '' G0.edgeSet := SimpleGraph.edgeSet_map e.toEmbedding G0
    rw [hbij, Set.ncard_image_of_injective _ (Sym2.map.injective e.injective), hG0_edges,
      Set.ncard_coe_finset, hE'_card]
  obtain ⟨u, v, huv, P, hP_path, hP_inj, hP_disj⟩ :=
    hconj 16 6 (by omega) (by omega) G hG_ncard
  let f : G →g ceGraph := (SimpleGraph.Hom.ofLE hG0_le).comp hiso.symm.toHom
  have hf_inj : Function.Injective f := fun a b hab => hiso.symm.injective hab
  let P0 : Fin 16 → ceGraph.Walk (f u) (f v) := fun i => (P i).map f
  have hP0_path : ∀ i, (P0 i).IsPath := fun i => (hP_path i).map hf_inj
  have hP0_inj : Function.Injective P0 := fun i j hij =>
    hP_inj (SimpleGraph.Walk.map_injective_of_injective hf_inj _ _ hij)
  have hP0_disj : Pairwise fun i j => SimpleGraph.InternallyDisjoint (P0 i) (P0 j) := by
    intro i j hij z hz1 hz2
    simp only [P0, SimpleGraph.Walk.support_map] at hz1 hz2
    have hmap_td : ∀ l : List (Fin (1 + 6 * (16 - 1))),
        (l.map f).tail.dropLast = (l.tail.dropLast).map f := by
      intro l
      rw [← List.map_tail, ← List.map_dropLast]
    rw [hmap_td] at hz1 hz2
    obtain ⟨z1, hz1', rfl⟩ := List.mem_map.mp hz1
    obtain ⟨z2, hz2', heq⟩ := List.mem_map.mp hz2
    exact List.disjoint_left.mp (hP_disj hij) hz1' (hf_inj heq ▸ hz2')
  exact ceGraph_no_16_paths (f u) (f v) (fun h => huv (hf_inj h)) P0 hP0_path hP0_inj hP0_disj

end MathlibExt.GraphTheory.DisjointPathsEdgeCountErdosProblem915Wanted

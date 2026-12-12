/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import MathlibExt.Combinatorics.SimpleGraph.ResolvingSetLocallyFinite

/-!
# Ordinary resolving sets in a tree

A nonempty set of landmarks distinguishes all pairs of vertices precisely when deleting
any one vertex leaves at most one component without a landmark. Branches are actual
connected components of the induced graph, not a choice of rooted paths.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- **Ordinary distance resolution.** Each pair of different vertices has different
unweighted graph distances to some landmark. Equivalently the landmark distance vectors
are all distinct.

Source: Komjáthy and Ódor, [§2, Definition 2.1, p. 5](https://arxiv.org/pdf/2002.08503v2#page=5). -/
def ResolvesByDistance (T : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y, x ≠ y → ∃ w ∈ S, T.dist x w ≠ T.dist y w

private abbrev del (T : SimpleGraph V) (v : V) := T.induce ({v}ᶜ : Set V)
private abbrev comp (T : SimpleGraph V) (v x : V) (hx : x ≠ v) :=
  (del T v).connectedComponentMk ⟨x, hx⟩
private abbrev branch (T : SimpleGraph V) (v : V) (b : T.neighborSet v) :=
  comp T v b.val ((T.mem_neighborSet _ _).mp b.property).ne.symm

/-- **A vertex-deletion component contains a landmark.** The deleted vertex itself never
counts as a landmark of a surviving component, even if it belongs to the resolving set.

Source: Díaz, Pottonen, Serna and van Leeuwen, [§4.1, p. 13](https://arxiv.org/pdf/1107.2256v5#page=13),
for the landmark-free outward directions; components express those directions in a tree. -/
def HasBranchLandmark (T : SimpleGraph V) (S : Set V) (v : V)
    (C : (T.induce {v}ᶜ).ConnectedComponent) : Prop := ∃ z ∈ C.supp, z.val ∈ S

private theorem length_dist (ht : T.IsTree) {a b : V} {p : T.Walk a b} (hp : p.IsPath) :
    p.length = T.dist a b := by
  obtain ⟨q, hq⟩ := ht.connected.exists_walk_length_eq_dist a b
  exact (ht.existsUnique_path a b).unique hp (q.isPath_of_length_eq_dist hq) ▸ hq

private theorem via (ht : T.IsTree) {a b v : V} {p : T.Walk a b} (hp : p.IsPath)
    (hv : v ∈ p.support) : T.dist a b = T.dist a v + T.dist v b := by
  classical
  rw [← length_dist ht hp, ← length_dist ht (hp.takeUntil hv), ← length_dist ht (hp.dropUntil hv)]
  simpa only [Walk.length_append] using (congrArg Walk.length (p.take_spec hv)).symm

private theorem outside (ht : T.IsTree) {v a b : V} (ha : a ≠ v) (hb : b ≠ v)
    (dif : comp T v a ha ≠ comp T v b hb) : T.dist a b = T.dist a v + T.dist v b := by
  obtain ⟨p, hp, _⟩ := ht.existsUnique_path a b
  apply via ht hp
  by_contra hn
  have avoid (x) (hx : x ∈ p.support) : x ∈ ({v}ᶜ : Set V) := by rintro rfl; exact hn hx
  exact dif (ConnectedComponent.sound (p.induce _ avoid).reachable)

private theorem toward (ht : T.IsTree) {v b x : V} (vb : T.Adj v b) (hx : x ≠ v)
    (eq : comp T v b vb.ne.symm = comp T v x hx) : T.dist v x = T.dist b x + 1 := by
  obtain ⟨p, hp⟩ := (ConnectedComponent.exact eq).exists_isPath
  let emb := Embedding.induce (G := T) ({v}ᶜ : Set V)
  let q := p.map emb.toHom
  have hq : q.IsPath := hp.map (f := emb.toHom) emb.injective
  have avoid : v ∉ q.support := by
    rw [Walk.support_map]; rintro h
    obtain ⟨z, _, hz⟩ := List.mem_map.mp h
    exact z.property hz
  have hc : (Walk.cons vb q).IsPath := hq.cons avoid
  exact (length_dist ht hc).symm.trans (congrArg (· + 1) (length_dist ht hq))

private theorem neighbor_for (ht : T.IsTree) {v x : V} (hx : x ≠ v) :
    ∃ b : T.neighborSet v, branch T v b = comp T v x hx := by
  obtain ⟨p, hp, _⟩ := ht.existsUnique_path v x
  cases p with
  | nil => exact (hx rfl).elim
  | @cons _ b _ vb tail =>
    have miss := (Walk.cons_isPath_iff _ _).mp hp |>.2
    have avoid (a) (ha : a ∈ tail.support) : a ∈ ({v}ᶜ : Set V) := by rintro rfl; exact miss ha
    exact ⟨⟨b, vb⟩, ConnectedComponent.sound (tail.induce _ avoid).reachable⟩

private theorem branch_bij (ht : T.IsTree) (v : V) : Function.Bijective (branch T v) := by
  constructor
  · rintro ⟨b, vb⟩ ⟨c, vc⟩ eq
    have step := toward ht vb ((T.mem_neighborSet _ _).mp vc).ne.symm eq
    rw [T.dist_eq_one_iff_adj.mpr vc] at step
    exact Subtype.ext (ht.connected.dist_eq_zero_iff.mp (by omega : T.dist b c = 0))
  · intro C; induction C using ConnectedComponent.ind with
    | h z => exact neighbor_for ht z.property

-- At a vertex equidistant from x and y, follow the common first edge if there is one.
-- Each common step decreases the distance. The first divergence gives two different
-- deletion components, with x and y still equally far from the dividing vertex.
private theorem fork (ht : T.IsTree) {x y : V} (ne : x ≠ y) (v : V)
    (eq : T.dist v x = T.dist v y) :
    ∃ m, ∃ (hx : x ≠ m) (hy : y ≠ m), T.dist m x = T.dist m y ∧
      comp T m x hx ≠ comp T m y hy := by
  have hx : x ≠ v := by
    rintro rfl; rw [dist_self] at eq; exact ne (ht.connected.dist_eq_zero_iff.mp eq.symm)
  have hy : y ≠ v := by
    rintro rfl; rw [dist_self] at eq; exact hx (ht.connected.dist_eq_zero_iff.mp eq).symm
  by_cases diff : comp T v x hx = comp T v y hy
  · obtain ⟨b, act⟩ := neighbor_for ht hx
    have dx := toward ht b.property hx act
    have dy := toward ht b.property hy (act.trans diff)
    have decrease : T.dist v x > T.dist b.val x := by omega
    exact fork ht ne b.val (by omega)
  · exact ⟨v, hx, hy, eq, diff⟩
termination_by T.dist v x

private theorem branch_distinguishes (ht : T.IsTree) {v x y : V} (hx : x ≠ v) (hy : y ≠ v)
    (eq : T.dist v x = T.dist v y) (dif : comp T v x hx ≠ comp T v y hy)
    {S : Set V} (mark : T.HasBranchLandmark S v (comp T v x hx)) :
    ∃ w ∈ S, T.dist x w ≠ T.dist y w := by
  obtain ⟨⟨w, hw⟩, mem, ws⟩ := mark
  have same := (ConnectedComponent.mem_supp_iff _ _).mp mem
  obtain ⟨b, act⟩ := neighbor_for ht hx
  have dx := toward ht b.property hx act
  have dw := toward ht b.property hw (act.trans same.symm)
  have go := outside ht hy hw (fun bad => dif (same.symm.trans bad.symm))
  have tri := ht.connected.dist_triangle (u := x) (v := b.val) (w := w)
  rw [T.dist_comm (u := x) (v := b.val)] at tri
  rw [T.dist_comm (u := y) (v := v)] at go
  exact ⟨w, ws, by omega⟩

/-- **Tree resolving-set branch criterion.** A nonempty set of landmarks distinguishes
all vertices by ordinary distance iff at every vertex at most one connected component
after its deletion contains no landmark. No degree or finiteness assumption is needed.

Source: Díaz et al., [§4.1, Requirement 1 and Theorem 4.4, p. 13](https://arxiv.org/pdf/1107.2256v5#page=13),
for finite trees of order at least three. The vertex-deletion formulation and the smaller
orders with an explicitly nonempty landmark set are handled here. -/
theorem IsTree.resolvesByDistance_iff_branches (ht : T.IsTree) {S : Set V} (hs : S.Nonempty) :
    T.ResolvesByDistance S ↔ ∀ v, Set.Subsingleton
      {C : (T.induce {v}ᶜ).ConnectedComponent | ¬ T.HasBranchLandmark S v C} := by
  constructor
  · intro resolves v C miss D absent
    by_contra dif
    obtain ⟨b, rfl⟩ := (branch_bij ht v).2 C
    obtain ⟨c, rfl⟩ := (branch_bij ht v).2 D
    have ne : b.val ≠ c.val := fun h => dif (congrArg (branch T v) (Subtype.ext h))
    obtain ⟨w, ws, neq⟩ := resolves b c ne
    apply neq
    by_cases hw : w = v
    · subst w; rw [T.dist_eq_one_iff_adj.mpr ((T.mem_neighborSet _ _).mp b.property).symm,
        T.dist_eq_one_iff_adj.mpr ((T.mem_neighborSet _ _).mp c.property).symm]
    · have out (a : T.neighborSet v) (empty : ¬ T.HasBranchLandmark S v (branch T v a)) :
          T.dist a.val w = 1 + T.dist v w := by
        rw [outside ht ((T.mem_neighborSet _ _).mp a.property).ne.symm hw,
          T.dist_eq_one_iff_adj.mpr ((T.mem_neighborSet _ _).mp a.property).symm]
        rintro same
        exact empty ⟨⟨w, hw⟩, (ConnectedComponent.mem_supp_iff _ _).mpr same.symm, ws⟩
      rw [out b miss, out c absent]
  · intro only x y ne
    by_contra! identical
    obtain ⟨r, hr⟩ := hs
    obtain ⟨m, hx, hy, eq, dif⟩ := fork ht ne r (by
      rw [T.dist_comm (u := r) (v := x), T.dist_comm (u := r) (v := y)]; exact identical r hr)
    have empty (h : T.HasBranchLandmark S m (comp T m x hx)) :=
      branch_distinguishes ht hx hy eq dif h
    have reverse (h : T.HasBranchLandmark S m (comp T m y hy)) :=
      branch_distinguishes ht hy hx eq.symm (Ne.symm dif) h
    apply dif; apply only m
    · rintro h; obtain ⟨w, hw, bad⟩ := empty h; exact bad (identical w hw)
    · rintro h; obtain ⟨w, hw, bad⟩ := reverse h; exact bad (identical w hw).symm

private theorem component_count [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree) (v : V)
    [Fintype (del T v).ConnectedComponent] : Fintype.card (del T v).ConnectedComponent =
      T.degree v := (Fintype.card_of_bijective (branch_bij ht v)).symm.trans
        (T.card_neighborSet_eq_degree v)


/-- **Branch criterion without a landmark hypothesis for trees of order at least three.**
For such trees, the branch test itself forces the landmark set to be nonempty, so it
characterizes ordinary resolution even when the set is supplied with no side conditions.

Source: Díaz et al., [§4.1, Theorem 4.4, p. 13](https://arxiv.org/pdf/1107.2256v5#page=13). -/
theorem IsTree.resolvesByDistance_iff_branches_of_three_le_card [Finite V] (ht : T.IsTree)
    (large : 3 ≤ Nat.card V) (S : Set V) : T.ResolvesByDistance S ↔ ∀ v, Set.Subsingleton
      {C : (T.induce {v}ᶜ).ConnectedComponent | ¬ T.HasBranchLandmark S v C} := by
  classical
  by_cases present : S.Nonempty
  · exact ht.resolvesByDistance_iff_branches present
  let _ := Fintype.ofFinite V
  rw [Nat.card_eq_fintype_card] at large
  have notSmall : ¬ Subsingleton V := fun small => by
    have := Fintype.card_le_one_iff_subsingleton.mpr small; omega
  obtain ⟨x,y,ne⟩ := not_subsingleton_iff_nontrivial.mp notSmall
  constructor
  · intro r; obtain ⟨w, ws, _⟩ := r x y ne; exact (present ⟨w, ws⟩).elim
  · intro only
    have low (v : V) : T.degree v ≤ 1 := by
      let _ : Fintype (del T v).ConnectedComponent := Fintype.ofFinite _
      rw [← component_count ht, Fintype.card_le_one_iff_subsingleton]
      have miss (C : (del T v).ConnectedComponent) : ¬ T.HasBranchLandmark S v C := by
        rintro ⟨z, _, hz⟩; exact present ⟨_, hz⟩
      exact ⟨fun C D => only v (miss C) (miss D)⟩
    have total := Finset.sum_le_sum (s := Finset.univ) (fun v _ => low v)
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one] at total
    have hsum := T.sum_degrees_eq_twice_card_edges
    have hedge := ht.card_edgeFinset
    omega

/-- **Finite branch-hitting landmarks imply local finiteness.** If a nonempty finite
family leaves at most one empty branch at each vertex of a tree, every vertex has
finitely many neighbors, even without assuming that the whole tree is finite.

Source: Díaz et al., [§4.1, p. 13](https://arxiv.org/pdf/1107.2256v5#page=13), for the tree
criterion. This consequence uses the existing general resolving-set local-finiteness theorem. -/
theorem IsTree.finite_neighborSet_of_branch_test (ht : T.IsTree) {W : Finset V} (hw : W.Nonempty)
    (test : ∀ v, Set.Subsingleton
      {C : (T.induce {v}ᶜ).ConnectedComponent | ¬ T.HasBranchLandmark W v C}) (v : V) :
    (T.neighborSet v).Finite :=
  finite_neighborSet_of_resolving T ht.connected W
    ((ht.resolvesByDistance_iff_branches (S := (W : Set V)) hw).mpr test) v

/-- **Degree lower bound for an ordinary resolving set in a tree.** A finite resolving
family must have at least `degree(v) − 1` landmarks at any vertex `v`, since distinct
occupied components need distinct landmarks.

Source: Díaz et al., [§4.1, Requirement 1, p. 13](https://arxiv.org/pdf/1107.2256v5#page=13),
for the missing-direction bound; the cardinal inequality is derived here. -/
theorem IsTree.degree_le_card_resolving_add_one [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree)
    {W : Finset V} (res : T.ResolvesByDistance W) (v : V) : T.degree v ≤ W.card + 1 := by
  classical
  by_cases hs : W.Nonempty
  · let B := (del T v).ConnectedComponent
    let _ : Fintype B := Fintype.ofFinite _
    let f (x : {z // z ∈ W.erase v}) : B := comp T v x.val (Finset.ne_of_mem_erase x.property)
    let A := (W.erase v).attach.image f
    have miss (C : B) (absent : C ∉ A) : ¬ T.HasBranchLandmark W v C := by
      rintro ⟨⟨w, hw⟩, mem, ws⟩
      have h : w ∈ W.erase v := Finset.mem_erase.mpr ⟨hw, ws⟩
      exact absent (Finset.mem_image.mpr
        ⟨⟨w,h⟩, by simp, (ConnectedComponent.mem_supp_iff _ _).mp mem⟩)
    have only := (ht.resolvesByDistance_iff_branches (S := (W : Set V)) hs).mp res v
    have small : (Finset.univ \ A).card ≤ 1 := Finset.card_le_one.mpr (fun C hc D hd =>
      only (miss C (Finset.mem_sdiff.mp hc).2) (miss D (Finset.mem_sdiff.mp hd).2))
    have total := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ A)
    have bound : A.card ≤ W.card := Finset.card_image_le.trans (by
      rw [Finset.card_attach]; exact Finset.card_erase_le)
    rw [Finset.card_univ, component_count ht v] at total
    omega
  · by_cases pos : 0 < T.degree v
    · obtain ⟨w, hw⟩ := Finset.card_pos.mp (show 0 < (T.neighborFinset v).card by simpa using pos)
      have adj := (T.mem_neighborFinset v w).mp hw
      obtain ⟨z, hz, _⟩ := res v w adj.ne
      exact (hs ⟨z, hz⟩).elim
    · omega

private theorem leaf_in_branch [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree) (v : V)
    (C : (del T v).ConnectedComponent) : ∃ w ∈ C.supp, T.degree w.val = 1 := by
  classical
  obtain ⟨a, ha⟩ := C.nonempty_supp
  obtain ⟨x, hx, best⟩ := Finset.exists_max_image C.supp.toFinite.toFinset
    (fun z => T.dist v z.val) ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
  have xC := (Set.Finite.mem_toFinset _).mp hx
  have xv : x.val ≠ v := x.property
  obtain ⟨back, ba⟩ := neighbor_for ht (Ne.symm xv)
  have all (y : T.neighborSet x.val) : y = back := by
    by_contra ne
    have diff : branch T x.val y ≠ comp T x.val v xv.symm := fun eq =>
      ne ((branch_bij ht x.val).1 (eq.trans ba.symm))
    have xy : T.Adj x.val y.val := y.property
    have go := outside ht xy.ne.symm xv.symm diff
    rw [T.dist_eq_one_iff_adj.mpr xy.symm, T.dist_comm (u := y.val) (v := v),
      T.dist_comm (u := x.val) (v := v)] at go
    have yv : y.val ≠ v := by intro eq; rw [eq, dist_self] at go; omega
    let z : ({v}ᶜ : Set V) := ⟨y.val, yv⟩
    have adj : (del T v).Adj z x := xy.symm
    have zC := (ConnectedComponent.mem_supp_iff C z).mpr
      ((ConnectedComponent.sound adj.reachable).trans ((ConnectedComponent.mem_supp_iff C x).mp xC))
    have bound := best z ((Set.Finite.mem_toFinset _).mpr zC)
    change T.dist v y.val ≤ T.dist v x.val at bound
    omega
  refine ⟨x, xC, ?_⟩
  rw [← card_neighborFinset_eq_degree, Finset.card_eq_one]
  refine ⟨back.val, ?_⟩; ext y
  rw [mem_neighborFinset, Finset.mem_singleton]
  exact ⟨fun hy => congrArg Subtype.val (all ⟨y,hy⟩), fun e => e ▸ back.property⟩

private theorem low_degree [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree) (v : V)
    (deg : T.degree v ≤ 2) {W : Finset V} (many : 1 < W.card) :
    Set.Subsingleton {C : (del T v).ConnectedComponent | ¬T.HasBranchLandmark W v C} := by
  classical
  let _ : Fintype (del T v).ConnectedComponent := Fintype.ofFinite _
  obtain ⟨w, hw, ne⟩ := Finset.exists_mem_ne many v
  let A := comp T v w ne
  have hit : T.HasBranchLandmark W v A :=
    ⟨⟨w, ne⟩, (ConnectedComponent.mem_supp_iff _ _).mpr rfl, hw⟩
  have sz : (Finset.univ.erase A).card ≤ 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, component_count ht]; omega
  intro C hc D hd
  exact Finset.card_le_one.mp sz C (Finset.mem_erase.mpr ⟨fun e => hc (e ▸ hit), Finset.mem_univ _⟩)
    D (Finset.mem_erase.mpr ⟨fun e => hd (e ▸ hit), Finset.mem_univ _⟩)

/-- **Leaf basis of a subdivided star, omitting any specified arm.** In a finite tree
with hub `c` of degree at least three and all other degrees at most two, one can select
`degree(c) − 1` leaves forming an ordinary resolving set. The selected leaves occupy
exactly the deletion components other than the prescribed omitted component.

Source: Komjáthy and Ódor, [§2, Theorem 2.1 and its explanation, pp. 5–6](https://arxiv.org/pdf/2002.08503v2#page=5),
for the tree dimension formula and leaf choices on terminal arms. -/
theorem IsTree.subdividedStar_leaf_basis [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree)
    (c : V) (hub : 3 ≤ T.degree c) (arms : ∀ v, v ≠ c → T.degree v ≤ 2)
    (omitArm : (T.induce {c}ᶜ).ConnectedComponent) :
    ∃ W : Finset V, T.ResolvesByDistance W ∧ W.card = T.degree c - 1 ∧
      (∀ w ∈ W, T.degree w = 1) ∧ ∀ C, T.HasBranchLandmark W c C ↔ C ≠ omitArm := by
  classical
  let B := (del T c).ConnectedComponent
  let _ : Fintype B := Fintype.ofFinite _
  choose leaf inside degree using leaf_in_branch ht c
  let pick (C : B) : V := (leaf C).val
  have inj : Function.Injective pick := by
    intro C D eq
    have same : leaf C = leaf D := Subtype.ext eq
    exact ((ConnectedComponent.mem_supp_iff C _).mp (inside C)).symm.trans
      (same ▸ (ConnectedComponent.mem_supp_iff D _).mp (inside D))
  let W := (Finset.univ.erase omitArm).image pick
  have sz : W.card = T.degree c - 1 := by
    rw [Finset.card_image_of_injective _ inj, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ, component_count ht]
  have hit (C : B) : T.HasBranchLandmark W c C ↔ C ≠ omitArm := by
    constructor
    · rintro ⟨z, zC, hz⟩
      obtain ⟨D, hD, eq⟩ := Finset.mem_image.mp hz
      have same : leaf D = z := Subtype.ext eq
      have DC : D = C := ((ConnectedComponent.mem_supp_iff D _).mp (inside D)).symm.trans
        (same ▸ (ConnectedComponent.mem_supp_iff C _).mp zC)
      exact DC ▸ Finset.ne_of_mem_erase hD
    · intro ne
      exact ⟨leaf C, inside C, Finset.mem_image.mpr ⟨C, Finset.mem_erase.mpr ⟨ne, by simp⟩, rfl⟩⟩
  refine ⟨W, ?_, sz, ?_, hit⟩
  · have pos : 0 < W.card := by omega
    apply (ht.resolvesByDistance_iff_branches (S := (W : Set V)) (Finset.card_pos.mp pos)).mpr
    intro v; by_cases eq : v = c
    · subst v; intro C hc D hd
      have co : C = omitArm := by by_contra ne; exact hc ((hit C).mpr ne)
      have do' : D = omitArm := by by_contra ne; exact hd ((hit D).mpr ne)
      exact co.trans do'.symm
    · exact low_degree ht v (arms v eq) (by omega)
  · intro w hw; obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hw; exact degree C

/-- **Ordinary metric dimension of a subdivided star.** A finite tree with a single
branching vertex of degree `d ≥ 3` has minimum resolving-set size `d − 1`, independent
of the positive arm lengths. The least-element assertion includes both a witness and a
lower bound for every resolving set.

Source: Komjáthy and Ódor, [§2, Theorem 2.1, p. 5](https://arxiv.org/pdf/2002.08503v2#page=5),
for the leaf-minus-exterior-major-vertex formula, specialized here to one hub. -/
theorem IsTree.subdividedStar_metricDimension [Fintype V] [DecidableRel T.Adj] (ht : T.IsTree)
    (c : V) (hub : 3 ≤ T.degree c) (arms : ∀ v, v ≠ c → T.degree v ≤ 2) :
    IsLeast {k : ℕ | ∃ W : Finset V, T.ResolvesByDistance W ∧ W.card = k} (T.degree c - 1) := by
  classical
  have pos : 0 < (T.neighborFinset c).card := by rw [card_neighborFinset_eq_degree]; omega
  obtain ⟨b, hb⟩ := Finset.card_pos.mp pos
  obtain ⟨W, res, sz, _, _⟩ := ht.subdividedStar_leaf_basis c hub arms
    (branch T c ⟨b, (T.mem_neighborFinset c b).mp hb⟩)
  refine ⟨⟨W, res, sz⟩, ?_⟩
  rintro k ⟨F, good, rfl⟩; have := ht.degree_le_card_resolving_add_one good c; omega

end SimpleGraph

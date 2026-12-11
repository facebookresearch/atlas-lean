/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GraphTheory.BlossomContraction
public import MathlibExt.Combinatorics.Matching.BergeLemma
public import MathlibExt.Combinatorics.Matching.MaximumMatching

/-!
# Shrinking a blossom in a flower

A query through the contracted vertex enters a blossom through at most one unmatched edge.
An even arc from its attachment to the base preserves alternation. For the converse, flipping
the stem exposes the base without changing cardinality. An augmenting path then either avoids
the blossom or has a prefix that augments after contraction.
-/

public section

namespace MathlibExt.Combinatorics.Matching

open SimpleGraph MetaMathlibExt

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}

private abbrev Alt {u v : V} (M : G.Subgraph) (k : ℕ) (p : G.Walk u v) :=
  ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ (k + i) % 2 = 1

private theorem cycle_alt [Finite V] (hm : M.IsMatching) {b : V} {C : G.Walk b b}
    (hc : IsMatchingBlossom M C) (hb : IsBlossomBase M C b) : Alt M 0 C := by
  intro i; induction i with
  | zero =>
    intro hi
    have edge := C.toSubgraph_adj_getVert hi
    rw [C.getVert_zero] at edge ⊢
    exact iff_of_false (fun h ↦ hb.2 ⟨_, h, edge⟩) (by decide)
  | succ i ih =>
    intro hi
    have hn : C.getVert (i + 1) ≠ b := fun eq ↦ by
      have := (hc.1.getVert_endpoint_iff hi.le).mp eq; omega
    have cover : ∃ z, M.Adj (C.getVert (i + 1)) z ∧ C.toSubgraph.Adj (C.getVert (i + 1)) z := by
      by_contra no
      exact hn ((existsUnique_blossomBase M hm hc).unique
        ⟨C.mem_verts_toSubgraph.mpr (C.getVert_mem_support _), no⟩ hb)
    obtain ⟨z, hz, hcz⟩ := cover
    have side : z = C.getVert i ∨ z = C.getVert (i + 2) := by
      have mem : z ∈ C.toSubgraph.neighborSet (C.getVert (i + 1)) := hcz
      simpa [hc.1.neighborSet_toSubgraph_internal (by omega : i + 1 ≠ 0) hi] using mem
    have ne : C.getVert i ≠ C.getVert (i + 2) := by
      simpa using hc.1.getVert_sub_one_ne_getVert_add_one (i := i + 1) hi.le
    have pre := ih (by omega)
    rcases side with rfl | rfl
    · exact iff_of_false (fun h ↦ ne (hm.eq_of_adj_left hz h)) (by have := pre.mp hz.symm; omega)
    · exact iff_of_true hz (by
        have no := fun h ↦ ne (hm.eq_of_adj_left (M.adj_symm h) hz)
        have hnot := mt pre.mpr no; omega)

private theorem eq_cycle_data {a b : V} {B : G.Walk a a} {C : G.Walk b b}
    (hg : C.toSubgraph = B.toSubgraph) (hl : C.length = B.length) (hc : C.IsCycle)
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    IsMatchingBlossom M C ∧ IsBlossomBase M C b := by
  have he := congrArg Subgraph.edgeSet hg
  rw [C.edgeSet_toSubgraph, B.edgeSet_toSubgraph] at he
  exact ⟨⟨hc, by rw [he, hl]; exact hB.2⟩, by simpa only [IsBlossomBase, hg] using hb⟩

-- `cycle` starts and ends at the base. Its two prefixes leading to x in the two orientations
-- have lengths k and L-k. The trivial prefix wins when x is the base.
private def arcWord [DecidableEq V] (cycle : List V) (x : V) : List V :=
  let k := cycle.idxOf x
  if k % 2 = 0 then cycle.take (k + 1) else cycle.reverse.take (cycle.length - k)

private theorem arc_word_spec [Finite V] [DecidableEq V] (hm : M.IsMatching) {a b x : V}
    (B : G.Walk a a) (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) (hx : x ∈ B.support) :
    let C := B.rotate b (B.mem_verts_toSubgraph.mp hb.1)
    ∃ p : G.Walk b x, p.IsPath ∧ p.toSubgraph ≤ B.toSubgraph ∧ p.length < B.length ∧
      Even p.length ∧ Alt M 0 p ∧ p.support = arcWord C.support x := by
  intro C
  have hg : C.toSubgraph = B.toSubgraph := B.toSubgraph_rotate _
  have hl : C.length = B.length := B.length_rotate _ _
  have hc : C.IsCycle := (Walk.isCycle_rotate _).mpr hB.1
  have xC : x ∈ C.support := (B.mem_support_rotate_iff ..).mpr hx
  let k := C.support.idxOf x
  have hk : C.getVert k = x := by
    simpa only [Walk.length_takeUntil] using (Walk.getVert_length_takeUntil xC)
  have hlt : k < C.length := by
    by_cases eq : x = b
    · have h0 : k = 0 := by
        change C.support.idxOf x = 0; rw [eq, ← C.cons_tail_support]; exact List.idxOf_cons_self
      have := hc.three_le_length; omega
    · simpa only [Walk.length_takeUntil] using C.length_takeUntil_lt_length xC eq
  have pref (D : G.Walk b b) (dg : D.toSubgraph = B.toSubgraph) (dl : D.length = B.length)
      (dc : D.IsCycle) (j : ℕ) (hj : j < D.length) (he : Even j) (endpt : D.getVert j = x)
      (word : D.support.take (j + 1) = arcWord C.support x) :
      ∃ p : G.Walk b x, p.IsPath ∧ p.toSubgraph ≤ B.toSubgraph ∧ p.length < B.length ∧
        Even p.length ∧ Alt M 0 p ∧ p.support = arcWord C.support x := by
    let p := (D.take j).copy rfl endpt
    obtain ⟨hD, hbase⟩ := eq_cycle_data dg dl dc hB hb
    have len : p.length = j := by simp [p, Walk.take_length, min_eq_left hj.le]
    refine ⟨p, (Walk.isPath_copy ..).mpr (dc.isPath_take hj), ?_, len ▸ dl ▸ hj, len ▸ he, ?_, ?_⟩
    · change ((D.take j).copy rfl endpt).toSubgraph ≤ _
      have copy_eq {u v w : V} (t : G.Walk u v) (eq : v = w) :
          (t.copy rfl eq).toSubgraph = t.toSubgraph := by cases eq; rfl
      rw [copy_eq, ← dg]
      have sup := congrArg Walk.toSubgraph (D.append_take_drop_eq j)
      rw [Walk.toSubgraph_append] at sup; exact sup ▸ le_sup_left
    · intro i hi; rw [len] at hi
      simpa [p, Walk.getVert_copy, Walk.take_getVert, min_eq_right hi.le,
        min_eq_right (show i + 1 ≤ j by omega)] using cycle_alt hm hD hbase i (lt_trans hi hj)
    · simpa [p, Walk.support_copy, Walk.support_take] using word
  by_cases e : k % 2 = 0
  · exact pref C hg hl hc k hlt (Nat.even_iff.mpr e) hk (by simp [arcWord, k] at e ⊢; simp [e])
  · have bl := hB.2
    have even : Even (C.length - k) := by rw [Nat.even_iff]; omega
    apply pref C.reverse (C.toSubgraph_reverse.trans hg) ((Walk.length_reverse _).trans hl)
      hc.reverse (C.length - k) (by rw [Walk.length_reverse]; omega) even
    · rw [Walk.getVert_reverse, Nat.sub_sub_self hlt.le]; exact hk
    · change _ = (if k % 2 = 0 then _ else _)
      rw [ite_eq_right e, Walk.support_reverse, Walk.length_support]
      congr 1; omega

/-- **Even alternating arc of a blossom.** In a finite graph with a matching $M$, for every
vertex $x$ of a blossom with base $b$ there is a simple path from $b$ to $x$ along its cycle
edges. It has even length less than the cycle length and alternates starting outside $M$.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.5, 4.10 and 4.14, pp. 455–458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7),
for the odd circuit with a prescribed exposed vertex and its expansion. -/
theorem blossom_even_arc [Finite V] (hm : M.IsMatching) {a b x : V} (B : G.Walk a a)
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) (hx : x ∈ B.support) :
    ∃ p : G.Walk b x, p.IsPath ∧ p.toSubgraph ≤ B.toSubgraph ∧ p.length < B.length ∧
      Even p.length ∧ ∀ i < p.length, M.Adj (p.getVert i) (p.getVert (i + 1)) ↔ i % 2 = 1 := by
  classical
  obtain ⟨p, hp, hs, hl, he, ha, _⟩ := arc_word_spec hm B hB hb hx
  exact ⟨p, hp, hs, hl, he, by simpa [Alt] using ha⟩

private theorem alt_congr {x y : V} {p : G.Walk x y} {a b : ℕ} (h : a % 2 = b % 2)
    (hp : Alt M a p) : Alt M b p := by
  intro i hi; exact (hp i hi).trans (by omega)

private theorem alt_cons {x y z : V} {p : G.Walk y z} {h : G.Adj x y} {k : ℕ} :
    Alt M k (.cons h p) ↔ (M.Adj x y ↔ k % 2 = 1) ∧ Alt M (k + 1) p := by
  constructor
  · intro H
    refine ⟨by simpa using H 0 (by simp), ?_⟩
    intro i hi; simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
      H (i + 1) (by simpa using hi)
  · rintro ⟨head, tail⟩ (i | i) hi
    · simpa using head
    · simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using tail i (by simpa using hi)

private theorem alt_append {x y z : V} {p : G.Walk x y} {q : G.Walk y z} {k : ℕ}
    (ha : Alt M k p) (hb : Alt M (k + p.length) q) : Alt M k (p.append q) := by
  induction p generalizing k with
  | nil => simpa using hb
  | cons h p ih =>
    obtain ⟨hl, hr⟩ := alt_cons.mp ha
    exact alt_cons.mpr ⟨hl, ih hr (alt_congr (by simp; omega) hb)⟩

private theorem alt_reverse {x y : V} {p : G.Walk x y} {k j : ℕ} (ha : Alt M k p)
    (hpar : (k + p.length + 1) % 2 = j % 2) : Alt M j p.reverse := by
  intro i hi; rw [Walk.length_reverse] at hi
  have h := ha (p.length - (i + 1)) (by omega)
  rw [Walk.getVert_reverse, Walk.getVert_reverse, M.adj_comm]
  rw [show p.length - (i + 1) + 1 = p.length - i by omega] at h
  exact h.trans (by omega)

private abbrev Aug {x y : V} (M : G.Subgraph) (p : G.Walk x y) :=
  p.IsPath ∧ x ∉ M.verts ∧ y ∉ M.verts ∧ p.length % 2 = 1 ∧ Alt M 0 p

private theorem chain_iff_alt {s t : V} {p : G.Walk s t} (hf : s ∉ M.verts) :
    p.edges.IsChain (fun a b ↦ (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)) ↔ Alt M 0 p := by
  constructor
  · intro hc i
    induction i with
    | zero =>
      intro _; simp only [Walk.getVert_zero]; exact iff_of_false (fun h ↦ hf h.fst_mem) (by decide)
    | succ i ih =>
      intro hi
      have h := hc.getElem i (by simpa using hi)
      simp only [Walk.getElem_edges, Subgraph.mem_edgeSet] at h
      have prev := ih (by omega)
      have par : (0 + (i + 1)) % 2 = 1 ↔ ¬ (0 + i) % 2 = 1 := by omega
      rw [par, ← prev]; tauto
  · intro ha; apply List.isChain_iff_getElem.mpr
    intro i hi; rw [Walk.length_edges] at hi
    simp only [Walk.getElem_edges, Subgraph.mem_edgeSet, ha i (by omega), ha (i + 1) hi]
    intro eq; have := iff_of_eq eq; omega

private theorem aug_iff {s t : V} {p : G.Walk s t} :
    Aug M p ↔ s ≠ t ∧ p.support.Nodup ∧ s ∉ M.verts ∧ t ∉ M.verts ∧
      p.edges.IsChain (fun a b ↦ (a ∈ M.edgeSet) ≠ (b ∈ M.edgeSet)) ∧ 0 < p.length := by
  constructor
  · rintro ⟨hp, hs, ht, ho, ha⟩
    exact ⟨fun eq ↦ (by have := Walk.length_eq_zero_iff.mpr (hp.nil_iff_eq.mpr eq); omega),
      hp.support_nodup, hs, ht, (chain_iff_alt hs).mpr ha, by omega⟩
  · rintro ⟨_, hp, hs, ht, hc, hn⟩
    have ha := (chain_iff_alt hs).mp hc
    refine ⟨(Walk.isPath_def _).mpr hp, hs, ht, ?_, ha⟩
    have h := ha (p.length - 1) (by omega)
    rw [Nat.sub_add_cancel hn, p.getVert_length] at h
    have no : ¬ M.Adj (p.getVert (p.length - 1)) t := fun h ↦ ht h.snd_mem
    have := mt h.mpr no; omega

private theorem max_iff_no_aug [Finite V] (hm : M.IsMatching) :
    IsMaximumMatching G M ↔ ¬ ∃ (s t : V) (p : G.Walk s t), Aug M p := by
  rw [IsMaximumMatching, and_iff_right hm, berge_general G M hm]; apply not_congr
  constructor
  · rintro ⟨s, t, h, p, hs⟩; exact ⟨s, t, p, aug_iff.mpr ⟨h, hs⟩⟩
  · rintro ⟨s, t, p, ha⟩; obtain ⟨h, hs⟩ := aug_iff.mp ha; exact ⟨s, t, h, p, hs⟩

open Classical in
private theorem aug_finset_iff [Fintype V] {s t : V} (hm : M.IsMatching) (p : G.Walk s t) :
    IsAugmentingWalk M.edgeSet.toFinset p ↔ Aug M p := by
  classical
  have missed (x : V) : (∀ e ∈ M.edgeSet.toFinset, x ∉ e) ↔ x ∉ M.verts := by
    constructor
    · intro h hx; obtain ⟨y, hy, _⟩ := hm hx
      exact h s(x, y) (Set.mem_toFinset.mpr hy) (by simp)
    · intro h e he hx; obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hx
      exact h (M.edge_vert (Set.mem_toFinset.mp he))
  rw [aug_iff, IsAugmentingWalk, missed, missed]; simp only [Set.mem_toFinset]


-- `readTail` consumes one contracted edge. Only an unmatched edge at `none` needs a scan.
private def special {W : Type*} (k : ℕ) (x y : Option W) : Bool :=
  k % 2 == 0 && (x.isNone || y.isNone)

private def readTail {W : Type*} [DecidableEq V] (f : Option W → V) (cycle : List V)
    (row : W → List V) (inside : V → Bool) (k : ℕ) (x y : Option W) : List V :=
  let arc (w : W) := arcWord cycle ((row w).find? inside |>.getD (f none))
  if special k x y then
    match x, y with
    | some w, none => (arc w).reverse
    | none, some w => (f (some w) :: (arc w).reverse).reverse.tail
    | _, _ => [f y]
  else [f y]

private def emit {W : Type*} (part : ℕ → W → W → List V) (k : ℕ) (x : W) : List W → List V
  | [] => []
  | y :: ys => part k x y ++ emit part (k + 1) y ys

private def representative {W : Type*} (b : V) (out : W → V) : Option W → V
  | none => b
  | some w => out w

/-- **Expand the vertex list of a contracted augmenting path.** Given a closed cycle list
starting at the base, adjacency lists and a membership test for the cycle vertices, scan the
contracted path in order, starting with an unmatched edge. At its unmatched edge meeting the
contracted vertex, find the first incident neighbor on the cycle and insert the even cycle arc
in the required orientation. Other edges contribute only their next endpoint. The path and
cycle lists include endpoints; the cycle repeats its base at the end.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.8–4.10 and 4.14, pp. 456–458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8), for expansion
through a stored odd circuit. The adjacency-list routine specifies a choice of attachment. -/
def expandBlossomVertices {W : Type*} [DecidableEq V] (base : V) (outside : W → V)
    (cycle : List V) (row : W → List V) (inside : V → Bool) (path : List (Option W)) : List V :=
  match path with
  | [] => []
  | x :: xs =>
    let f := representative base outside
    f x :: emit (readTail f cycle row inside) 0 x xs

private abbrev BadOn {W : Type*} {H : SimpleGraph W} {s t : W}
    (bad : Sym2 W → Prop) (p : H.Walk s t) := ∃ e ∈ p.edges, bad e

-- Distinct unmatched path edges cannot both meet the same vertex: their indices have equal
-- parity, while a common vertex on a simple path forces the two positions to be consecutive.
private theorem one_bad {W : Type*} {H : SimpleGraph W} {K : H.Subgraph} {s t : W}
    (p : H.Walk s t) (hp : p.IsPath) {k : ℕ} (ha : Alt K k p) (z : W) :
    ∀ e ∈ p.edges, z ∈ e → e ∉ K.edgeSet → ∀ g ∈ p.edges, z ∈ g → g ∉ K.edgeSet → e = g := by
  intro e he hz hn g hg hz' hn'
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp he
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hg
  have li : i < p.length := by simpa using hi
  have lj : j < p.length := by simpa using hj
  rw [p.getElem_edges] at hz hn; rw [p.getElem_edges] at hz' hn'
  have pi := mt (ha i li).mpr hn
  have pj := mt (ha j lj).mpr hn'
  obtain h | h := Sym2.mem_iff.mp hz <;> obtain h' | h' := Sym2.mem_iff.mp hz'
  all_goals
    have eq := hp.getVert_injOn (show _ ≤ p.length by omega) (show _ ≤ p.length by omega)
      (h.symm.trans h')
    have ij : i = j := by omega
    exact (by cases ij; rfl)

private abbrev Segment {W : Type*} (f : W → V) (bad : Sym2 W → Prop)
    (M : G.Subgraph) (k limit : ℕ) (x y : W) (r : G.Walk (f x) (f y)) :=
  r.IsPath ∧ Alt M k r ∧ r.length % 2 = 1 ∧ r.length ≤ 1 + limit ∧
    (¬ bad s(x, y) → r.length = 1) ∧ ∀ z ∈ r.support, z = f x ∨ z = f y ∨
      (z ∉ Set.range f ∧ bad s(x, y))

-- Replace the unique distinguished edge by its segment. All other segments have length one.
-- The extra vertices lie outside the range of the embedding, so they cannot meet the exterior.
private theorem expand_segments {W : Type*} {H : SimpleGraph W} {K : H.Subgraph}
    {f : W → V} (hinj : Function.Injective f) (bad : Sym2 W → Prop) (limit : ℕ)
    (part : ℕ → W → W → List V)
    (step : ∀ (x y : W) (k : ℕ), H.Adj x y → (K.Adj x y ↔ k % 2 = 1) →
      ∃ r : G.Walk (f x) (f y), Segment f bad M k limit x y r ∧ r.support.tail = part k x y)
    {s t : W} (p : H.Walk s t) (hp : p.IsPath) (k : ℕ) (ha : Alt K k p)
    (unique : ∀ e ∈ p.edges, bad e → ∀ g ∈ p.edges, bad g → e = g) :
    ∃ q : G.Walk (f s) (f t), q.IsPath ∧ Alt M k q ∧ q.length % 2 = p.length % 2 ∧
      q.length ≤ p.length + limit ∧ (¬BadOn bad p → q.length = p.length) ∧
      q.support.tail = emit part k s p.support.tail ∧
      ∀ z ∈ q.support, (∃ w ∈ p.support, f w = z) ∨ (z ∉ Set.range f ∧ BadOn bad p) := by
  induction p generalizing k with
  | nil =>
    refine ⟨.nil, Walk.IsPath.nil, by simp [Alt], rfl, by simp, fun _ ↦ rfl, rfl, ?_⟩
    intro z hz; exact .inl ⟨_, List.mem_singleton_self _, (List.mem_singleton.mp hz).symm⟩
  | @cons x y t h p ih =>
    obtain ⟨head, tail⟩ := alt_cons.mp ha
    obtain ⟨r, ⟨hr, ar, pr, lr, normal, rs⟩, rword⟩ := step x y k h head
    have tailmem {e : Sym2 W} (he : e ∈ p.edges) : e ∈ (p.cons h).edges := List.mem_cons_of_mem _ he
    have headmem : s(x, y) ∈ (p.cons h).edges := List.mem_cons_self
    obtain ⟨q, hq, aq, pq, lq, nq, qword, qs⟩ := ih hp.of_cons (k + 1) tail
      (fun e he be g hg bg ↦ unique e (tailmem he) be g (tailmem hg) bg)
    have notBoth (hbad : bad s(x, y)) : ¬BadOn bad p := by
      rintro ⟨e, he, be⟩
      have no : s(x, y) ∉ p.edges := (List.nodup_cons.mp hp.isTrail.edges_nodup).1
      exact no ((unique _ headmem hbad _ (tailmem he) be).symm ▸ he)
    have simple : (r.append q).IsPath := by
      apply (Walk.isPath_append ..).mpr ⟨hr, hq.tail, List.disjoint_left.mpr ?_⟩
      intro z zr zt
      have zq : z ∈ q.support := List.tail_subset _ zt
      have noY : z ≠ f y := by
        rintro rfl
        have nd := hq.support_nodup; rw [← q.cons_tail_support] at nd
        exact (List.nodup_cons.mp nd).1 zt
      rcases rs z zr with rfl | same | ⟨out, be⟩
      · rcases qs _ zq with ⟨w, hw, eq⟩ | ⟨out, _⟩
        · exact ((Walk.cons_isPath_iff h p).mp hp).2 (hinj eq ▸ hw)
        · exact out ⟨_, rfl⟩
      · exact noY same
      · rcases qs z zq with ⟨w, _, eq⟩ | ⟨_, badTail⟩
        · exact out ⟨w, eq⟩
        · exact notBoth be badTail
    refine ⟨r.append q, simple, alt_append ar (alt_congr (by omega) aq), ?_, ?_, ?_, ?_, ?_⟩
    · rw [Walk.length_append, Walk.length_cons]; omega
    · rw [Walk.length_append, Walk.length_cons]
      by_cases be : bad s(x, y)
      · rw [nq (notBoth be)]; omega
      · rw [normal be]; omega
    · intro clean; rw [Walk.length_append, Walk.length_cons, normal (fun b ↦ clean ⟨_, headmem, b⟩),
        nq (fun ⟨e, he, be⟩ ↦ clean ⟨e, tailmem he, be⟩)]; omega
    · rw [Walk.tail_support_append, rword, qword]
      change _ = emit part k x p.support
      conv_rhs => rw [← p.cons_tail_support]
      rfl
    · intro z hz; rcases (Walk.mem_support_append_iff ..).mp hz with zr | zq
      · rcases rs z zr with rfl | rfl | ⟨out, b⟩
        · exact .inl ⟨_, List.mem_cons_self, rfl⟩
        · exact .inl ⟨_, List.mem_cons_of_mem _ p.start_mem_support, rfl⟩
        · exact .inr ⟨out, _, headmem, b⟩
      · rcases qs z zq with ⟨w, hw, eq⟩ | ⟨out, e, he, be⟩
        · exact .inl ⟨w, List.mem_cons_of_mem _ hw, eq⟩
        · exact .inr ⟨out, e, tailmem he, be⟩

private theorem crossing_base [Finite V] (hm : M.IsMatching) {a b x y : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) (hx : x ∉ B.toSubgraph.verts)
    (hy : y ∈ B.toSubgraph.verts) (hxy : M.Adj x y) : y = b := by
  apply (existsUnique_blossomBase M hm hB).unique _ hb
  refine ⟨hy, ?_⟩; rintro ⟨w, hw, hc⟩
  exact hx (hm.eq_of_adj_left hw hxy.symm ▸ hc.snd_mem)

private theorem outside_missed [Finite V] (hm : M.IsMatching) {a b : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    ∀ z : Option D, z ∉ K.verts ↔ f z ∉ M.verts := by
  intro D K f z
  obtain ⟨hmK, kept, base⟩ := blossomContraction_isMatching M hm hB hb
  have outside {y : V} (hy : M.Adj b y) : y ∈ D := by
    intro hin
    have hny : IsBlossomBase M B y := ⟨hin, by
      rintro ⟨w, hym, hc⟩
      have eq := hm.eq_of_adj_left hym hy.symm
      exact hb.2 ⟨y, hy, eq ▸ hc.symm⟩⟩
    exact (M.adj_sub hy).ne ((existsUnique_blossomBase M hm hB).unique hb hny)
  apply not_congr
  constructor
  · intro hz; obtain ⟨y, hy, _⟩ := hmK hz
    cases z <;> cases y
    · exact ((K.adj_sub hy).ne rfl).elim
    · exact ((base _).mp hy.symm).snd_mem
    · exact ((base _).mp hy).fst_mem
    · exact ((kept _ _).mp hy).fst_mem
  · intro h; obtain ⟨y, hy, _⟩ := hm h
    cases z with
    | none => exact ((base ⟨y, outside hy⟩).mpr hy.symm).snd_mem
    | some x =>
      by_cases hyD : y ∈ D
      · exact ((kept x ⟨y, hyD⟩).mpr hy).fst_mem
      · have hxy : K.Adj (some x) none := by
          apply (base x).mpr
          have eq := crossing_base hm hB hb x.property (by simpa [D] using hyD) hy
          exact eq ▸ hy
        exact hxy.fst_mem

private theorem append_first {x y z : V} (hxy : G.Adj x y) (p : G.Walk y z) (hp : p.IsPath)
    (fresh : x ∉ p.support) (ha : Alt M 1 p) (un : ¬ M.Adj x y) :
    (p.cons hxy).IsPath ∧ Alt M 0 (p.cons hxy) :=
  ⟨(Walk.cons_isPath_iff ..).mpr ⟨hp, fresh⟩, alt_cons.mpr ⟨iff_of_false un (by decide), ha⟩⟩

private theorem boundary_segment [Finite V] [DecidableEq V] (hm : M.IsMatching) {a b : V}
    {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    ∀ (x : D) (y : V), y ∈ B.toSubgraph.verts → G.Adj x y → ¬ K.Adj (some x) none →
      ∃ r : G.Walk (x : V) b, r.IsPath ∧ Alt M 0 r ∧ r.length % 2 = 1 ∧ r.length ≤ 1 + B.length ∧
        (∀ z ∈ r.support, z = x ∨ z = b ∨ z ∉ Set.range f) ∧
        r.support = (x : V) ::
          (arcWord (B.rotate b (B.mem_verts_toSubgraph.mp hb.1)).support y).reverse := by
  intro D K f x y hin hxy hnot
  obtain ⟨p, hp, incl, small, ev, ha, word⟩ :=
    arc_word_spec hm B hB hb (B.mem_verts_toSubgraph.mp hin)
  have ar : Alt M 1 p.reverse := alt_reverse (M := M) (k := 0) ha
    (by have := Nat.even_iff.mp ev; omega)
  have inside {z : V} (hz : z ∈ p.reverse.support) : z ∈ B.toSubgraph.verts := by
    exact incl.1 (p.mem_verts_toSubgraph.mpr (by simpa using hz))
  have un : ¬ M.Adj x y := by
    intro h; apply hnot
    apply ((blossomContraction_isMatching M hm hB hb).2.2 x).mpr
    exact crossing_base hm hB hb x.property hin h ▸ h
  obtain ⟨simple, alt⟩ :=
    append_first hxy p.reverse hp.reverse (fun hz ↦ x.property (inside hz)) ar un
  refine ⟨p.reverse.cons hxy, simple, alt, ?_, ?_, ?_, ?_⟩
  · simp only [Walk.length_cons, Walk.length_reverse]; have := Nat.even_iff.mp ev; omega
  · simp only [Walk.length_cons, Walk.length_reverse]; omega
  · intro z hz; rcases List.mem_cons.mp hz with hx | hz
    · exact .inl hx
    · by_cases he : z = b
      · exact .inr (.inl he)
      · refine .inr (.inr ?_); rintro ⟨(_ | w), rfl⟩
        · exact he rfl
        · exact w.property (inside hz)
  · simp [Walk.support_cons, Walk.support_reverse, word]

private theorem segment_reverse {W : Type*} (f : W → V) (bad : Sym2 W → Prop) {k l : ℕ} {x y : W}
    {r : G.Walk (f x) (f y)} (h : Segment f bad M k l x y r) :
    Segment f bad M k l y x r.reverse := by
  obtain ⟨hp, ha, par, bound, clean, mem⟩ := h
  refine ⟨hp.reverse, alt_reverse ha (by omega), by simpa using par, by simpa using bound, ?_, ?_⟩
  · intro hn; simpa using clean (Sym2.eq_swap ▸ hn)
  · intro z hz; have h := mem z (by simpa using hz)
    rw [Sym2.eq_swap] at h; tauto

private theorem edge_segments [Finite V] [DecidableEq V] (hm : M.IsMatching) {a b : V}
    {B : G.Walk a a} (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    let bad := fun e : Sym2 (Option D) ↦ none ∈ e ∧ e ∉ K.edgeSet
    let C := B.rotate b (B.mem_verts_toSubgraph.mp hb.1)
    ∀ (row : D → List V) (flag : V → Bool), (∀ x y, y ∈ row x ↔ G.Adj x y) →
      (∀ y, flag y = true ↔ y ∈ B.toSubgraph.verts) →
    ∀ (x y : Option D) (k : ℕ), (G.contractOutside D).Adj x y → (K.Adj x y ↔ k % 2 = 1) →
      ∃ r : G.Walk (f x) (f y), Segment f bad M k B.length x y r ∧
        r.support.tail = readTail f C.support row flag k x y := by
  intro D K f bad C row flag rows flags
  obtain ⟨_, kept, base⟩ := blossomContraction_isMatching M hm hB hb
  have one {x y : Option D} {k : ℕ} (h : G.Adj (f x) (f y)) (par : M.Adj (f x) (f y) ↔ k % 2 = 1) :
      Segment f bad M k B.length x y h.toWalk := by
    refine ⟨(Path.singleton h).prop, alt_cons.mpr ⟨par, by simp [Alt]⟩,
      rfl, by simp, fun _ ↦ rfl, ?_⟩
    intro z hz; have hmem : z = f x ∨ z = f y := by simpa using hz
    tauto
  have bound (x : D) (k : ℕ) (h : (G.contractOutside D).Adj (some x) none)
      (par : K.Adj (some x) none ↔ k % 2 = 1) :
      ∃ r : G.Walk (f (some x)) (f none), Segment f bad M k B.length (some x) none r ∧
        r.support.tail = readTail f C.support row flag k (some x) none ∧
        r.reverse.support.tail = readTail f C.support row flag k none (some x) := by
    by_cases hy : K.Adj (some x) none
    · let e := M.adj_sub ((base x).mp hy)
      refine ⟨e.toWalk, one (x := some x) (y := none) e ((base x).symm.trans par), ?_, ?_⟩ <;>
        simp [readTail, special, par.mp hy] <;> rfl
    · obtain ⟨y, hyD, hxy⟩ := (contractOutside_adj_none ..).mp h
      have good : ∃ z ∈ row x, flag z = true :=
        ⟨y,(rows _ _).mpr hxy,(flags y).mpr (by simpa [D] using hyD)⟩
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr good)
      have hit := (flags w).mp (List.find?_some hw)
      have adj := (rows _ _).mp (List.mem_of_find?_eq_some hw)
      obtain ⟨r, hp, ha, odd, len, mem, hword⟩ := boundary_segment hm hB hb x w hit adj hy
      have be : bad s(some x, none) := ⟨by simp, hy⟩
      have k0 : k % 2 = 0 := by have := mt par.mpr hy; omega
      refine ⟨r, ⟨hp, alt_congr (by omega) ha, odd, len, fun no ↦ (no be).elim, ?_⟩, ?_, ?_⟩
      · intro z hz; specialize mem z hz; tauto
      · change r.support.tail = readTail f C.support row flag k (some x) none
        have eq := congrArg List.tail hword
        simpa [readTail, special, k0, hw, C] using eq
      · have eq := congrArg (fun l ↦ l.reverse.tail) hword
        simpa [readTail, special, k0, hw, C, f, Walk.support_reverse] using eq
  intro x y k h par
  cases x with
  | none =>
    cases y with
    | none => exact (h.ne rfl).elim
    | some y =>
      obtain ⟨r, hr, _, rev⟩ := bound y k h.symm ((K.adj_comm _ _).trans par)
      exact ⟨r.reverse, segment_reverse f bad hr, rev⟩
  | some x =>
    cases y with
    | none => obtain ⟨r, hr, word, _⟩ := bound x k h par; exact ⟨r, hr, word⟩
    | some y =>
      have hxy := (contractOutside_adj_some ..).mp h
      exact ⟨hxy.toWalk, one (x := some x) (y := some y) hxy ((kept x y).symm.trans par),
        by simp [readTail, special]; rfl⟩

private theorem emit_clean {W : Type*} [DecidableEq V] (f : Option W → V) (cycle : List V)
    (row : W → List V) (inside : V → Bool) (ys : List (Option W)) : ∀ x k, none ∉ x :: ys →
      emit (readTail f cycle row inside) k x ys = ys.map f := by
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    rintro x k h
    have ht : none ∉ y :: ys := fun hit ↦ h (List.mem_cons_of_mem _ hit)
    simp only [emit, ih y (k + 1) ht, List.map_cons]
    cases x <;> cases y <;> simp_all [readTail, special]

private theorem lift_render [Finite V] [DecidableEq V] (hm : M.IsMatching) {a b : V}
    {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    let C := B.rotate b (B.mem_verts_toSubgraph.mp hb.1)
    ∀ (row : D → List V) (flag : V → Bool), (∀ x y, y ∈ row x ↔ G.Adj x y) →
      (∀ y, flag y = true ↔ y ∈ B.toSubgraph.verts) →
      ∀ {s t} (p : (G.contractOutside D).Walk s t), Aug K p →
        ∃ q : G.Walk (f s) (f t), Aug M q ∧ q.length ≤ p.length + B.length ∧
          (none ∉ p.support → q.support = p.support.map f) ∧
          q.support = expandBlossomVertices b Subtype.val C.support row flag p.support := by
  intro D K f C row flag rows flags s t p aug
  obtain ⟨hp, hs, ht, odd, alt⟩ := aug
  let bad := fun e : Sym2 (Option D) ↦ none ∈ e ∧ e ∉ K.edgeSet
  have injective : Function.Injective f := by
    refine Option.injective_iff.mpr ⟨Subtype.val_injective, ?_⟩
    rintro ⟨x, hx⟩; exact x.property ((show (x : V) = b from hx).symm ▸ hb.1)
  have missed := outside_missed hm hB hb
  obtain ⟨q, hq, aq, lq, bound, _, word, _⟩ := expand_segments (K := K) injective bad B.length
    (readTail f C.support row flag) (edge_segments hm hB hb row flag rows flags) p hp 0 alt
    (fun e he be g hg bg ↦ one_bad p hp alt none e he be.1 be.2 g hg bg.1 bg.2)
  refine ⟨q, ⟨hq,(missed _).mp hs,(missed _).mp ht, lq.trans odd, aq⟩, bound, ?_, ?_⟩
  · intro avoid; rw [← p.cons_tail_support] at avoid ⊢
    rw [← q.cons_tail_support, word, emit_clean _ _ _ _ _ _ _ avoid]; rfl
  · conv_rhs => rw [← p.cons_tail_support]
    have feq : representative b (Subtype.val : D → V) = f := by
      funext o; cases o <;> rfl
    refine q.cons_tail_support.symm.trans ((congrArg (List.cons _) word).trans ?_)
    exact congrArg (fun g : Option D → V ↦ g s :: emit (readTail g C.support row flag) 0 s
      p.support.tail) feq.symm

private theorem lift_aug [Finite V] (hm : M.IsMatching) {a b : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    ∀ {s t} (p : (G.contractOutside D).Walk s t), Aug K p →
      ∃ q : G.Walk (f s) (f t), Aug M q ∧ q.length ≤ p.length + B.length ∧
        (none ∉ p.support → q.support = p.support.map f) := by
  classical
  let _ := Fintype.ofFinite V
  intro D K f s t p h
  obtain ⟨q, aug, size, avoid, _⟩ := lift_render hm hB hb (fun x ↦ (G.neighborFinset x.val).toList)
    (fun y ↦ decide (y ∈ B.toSubgraph.verts)) (by simp) (by simp) p h
  exact ⟨q, aug, size, avoid⟩

private theorem exposed_max [Finite V] (hm : M.IsMatching) {a b : V} {B : G.Walk a a}
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) (free : b ∉ M.verts)
    (hmax : IsMaximumMatching _ (blossomContraction M B)) : IsMaximumMatching G M := by
  classical
  let S := B.toSubgraph.verts
  let D := Sᶜ
  let H := G.contractOutside D
  let K := blossomContraction M B
  obtain ⟨hk, kept, base⟩ := blossomContraction_isMatching M hm hB hb
  have missed := outside_missed hm hB hb
  have noneFree : none ∉ K.verts := (missed none).mpr free
  have cut {u t : V} (p : G.Walk u t) : ∀ (hu : u ∈ D) (k : ℕ), p.IsPath → t ∉ M.verts →
      (k + p.length) % 2 = 1 → Alt M k p → ∃ (z : Option D) (q : H.Walk (some ⟨u, hu⟩) z),
        q.IsPath ∧ z ∉ K.verts ∧ (k + q.length) % 2 = 1 ∧ Alt K k q ∧
          ∀ d : D, some d ∈ q.support → d.val ∈ p.support := by
    induction p with
    | @nil u =>
      intro hu k _ ht ho _
      refine ⟨some ⟨u, hu⟩,.nil, Walk.IsPath.nil,(missed _).mpr ht, ho, by simp [Alt], ?_⟩
      intro d hd
      exact List.mem_singleton.mpr
        (congrArg Subtype.val (Option.some.inj (List.mem_singleton.mp hd)))
    | @cons u v t e p ih =>
      intro hu k hp ht ho ha
      let du : D := ⟨u, hu⟩
      obtain ⟨a0, at'⟩ := alt_cons.mp ha
      obtain ⟨hp', fresh⟩ := (Walk.cons_isPath_iff ..).mp hp
      by_cases hv : v ∈ D
      · let dv : D := ⟨v, hv⟩
        let ek : H.Adj (some du) (some dv) := (contractOutside_adj_some ..).mpr e
        obtain ⟨z, q, nq, hz, oq, aq, sub⟩ := ih hv (k + 1) hp' ht
          (by simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ho) at'
        refine ⟨z,.cons ek q,(Walk.cons_isPath_iff ..).mpr ⟨nq, fun h ↦ fresh (sub du h)⟩, hz,
          by simpa [Nat.add_comm, Nat.add_assoc, Nat.add_left_comm] using oq,
          alt_cons.mpr ⟨(kept du dv).trans a0, aq⟩, ?_⟩
        intro d hd; rcases List.mem_cons.mp hd with eq | mem
        · exact List.mem_cons.mpr (.inl (congrArg Subtype.val (Option.some.inj eq)))
        · exact List.mem_cons_of_mem _ (sub d mem)
      · let ek : H.Adj (some du) none := (contractOutside_adj_none ..).mpr ⟨v, hv, e⟩
        have nk : ¬ K.Adj (some du) none := fun h ↦ noneFree h.snd_mem
        have ph : ¬ k % 2 = 1 := by
          intro ph; have mat := a0.mpr ph
          have eq := crossing_base hm hB hb hu (by simpa [D, S] using hv) mat
          exact free (eq ▸ mat.snd_mem)
        refine ⟨none, ek.toWalk, (Path.singleton ek).prop, noneFree,
          by change (k + 1) % 2 = 1; omega,
          alt_cons.mpr ⟨iff_of_false nk ph, by simp [Alt]⟩, ?_⟩
        intro d hd; have eq : d = du := by simpa using hd
        exact List.mem_cons.mpr (.inl (congrArg Subtype.val eq))
  have push {s t : V} (p : G.Walk s t) (hs : s ∈ D) (hp : Aug M p) :
      ∃ (u v : Option D) (q : H.Walk u v), Aug K q := by
    obtain ⟨path, fs, ft, odd, alt⟩ := hp
    obtain ⟨z, q, nq, fz, oq, aq, _⟩ := cut p hs 0 path ft (by simpa using odd) alt
    exact ⟨_, z, q, nq,(missed _).mpr fs, fz, by simpa using oq, aq⟩
  have fb {v : V} (hv : v ∉ D) (fv : v ∉ M.verts) : v = b := by
    apply (existsUnique_blossomBase M hm hB).unique _ hb
    exact ⟨by simpa [D, S] using hv, fun ⟨_, h, _⟩ ↦ fv h.fst_mem⟩
  apply (max_iff_no_aug hm).mpr
  rintro ⟨s, t, p, hp⟩; apply (max_iff_no_aug hk).mp hmax
  by_cases hs : s ∈ D
  · exact push p hs hp
  · have ht : t ∈ D := by
      by_contra h; exact (aug_iff.mp hp).1 ((fb hs hp.2.1).trans (fb h hp.2.2.1).symm)
    exact push p.reverse ht ⟨hp.1.reverse, hp.2.2.1, hp.2.1, by simpa using hp.2.2.2.1,
      alt_reverse hp.2.2.2.2 (by have := hp.2.2.2.1; omega)⟩

-- Moving the exposed vertex by two stem edges is just swapping its label with that of the
-- matched endpoint. This permutation preserves cardinality and fixes every other matching edge.
private theorem swap_two {x y z : V} (hm : M.IsMatching) (hx : x ∉ M.verts)
    (hxy : G.Adj x y) (hyz : M.Adj y z) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.edgeSet.ncard = M.edgeSet.ncard ∧ z ∉ N.verts ∧
      ∀ {a d}, s(a, d) ≠ s(x, y) → s(a, d) ≠ s(y, z) → (N.Adj a d ↔ M.Adj a d) := by
  classical
  let f := Equiv.swap x z
  have fi (a : V) : f (f a) = a := by simp [f]
  have fz : f z = x := by simp [f]
  have fy : f y = y := Equiv.swap_apply_of_ne_of_ne hxy.ne.symm (M.adj_sub hyz).ne
  have classify {a d : V} (h : M.Adj a d) :
      (f a = a ∧ f d = d) ∨ (a = z ∧ d = y) ∨ (a = y ∧ d = z) := by
    by_cases haz : a = z
    · subst a; exact .inr (.inl ⟨rfl, hm.eq_of_adj_left h hyz.symm⟩)
    by_cases hdz : d = z
    · subst d; exact .inr (.inr ⟨hm.eq_of_adj_left h.symm hyz.symm, rfl⟩)
    exact .inl ⟨Equiv.swap_apply_of_ne_of_ne (fun e ↦ hx (e ▸ h.fst_mem)) haz,
      Equiv.swap_apply_of_ne_of_ne (fun e ↦ hx (e ▸ h.snd_mem)) hdz⟩
  have mapAdj {a d : V} (h : M.Adj a d) : G.Adj (f a) (f d) := by
    rcases classify h with ⟨ea, ed⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simpa only [ea, ed] using M.adj_sub h
    · simpa only [fz, fy] using hxy
    · simpa only [fz, fy] using hxy.symm
  let N : G.Subgraph := {
    verts := f ⁻¹' M.verts
    Adj := fun a d ↦ M.Adj (f a) (f d)
    adj_sub := fun h ↦ by simpa only [fi] using mapAdj h
    edge_vert := fun h ↦ h.fst_mem
    symm := ⟨fun _ _ h ↦ h.symm⟩ }
  have hN : N.IsMatching := by
    intro a ha; obtain ⟨d, hd, hu⟩ := hm ha
    refine ⟨f d, by change M.Adj (f a) (f (f d)); rwa [fi], ?_⟩
    intro e he; have eq := hu (f e) he; exact (fi e).symm.trans (congrArg f eq)
  have edges : Sym2.map f '' N.edgeSet = M.edgeSet := by
    apply Set.Subset.antisymm
    · rintro _ ⟨⟨a, d⟩, h, rfl⟩; exact h
    · rintro ⟨a, d⟩ h; refine ⟨s(f a, f d), ?_, ?_⟩
      · change M.Adj a d at h; change M.Adj (f (f a)) (f (f d)); simpa only [fi] using h
      · simp only [Sym2.map_mk, fi]
  have count := Set.ncard_image_of_injective N.edgeSet (Sym2.map.injective f.injective)
  rw [edges] at count
  have unchanged {a d : V} (h : M.Adj a d) : M.Adj (f a) (f d) ∨ s(a, d) = s(y, z) := by
    rcases classify h with ⟨ea, ed⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .inl (by simpa only [ea, ed] using h)
    · exact .inr Sym2.eq_swap
    · exact .inr rfl
  refine ⟨N, hN, count.symm, by change f z ∉ M.verts; rwa [fz], ?_⟩
  intro a d hn1 hn2
  change M.Adj (f a) (f d) ↔ M.Adj a d
  constructor
  · intro h; rcases unchanged h with ok | bad
    · simpa only [fi] using ok
    · have eq := congrArg (Sym2.map f) bad
      simp only [Sym2.map_mk, fi, fy, fz] at eq
      exact (hn1 (eq.trans Sym2.eq_swap)).elim
  · exact fun h ↦ (unchanged h).resolve_right hn2

private theorem flip_stem {M : G.Subgraph} {r b : V} (P : G.Walk r b)
    (hm : M.IsMatching) (hr : r ∉ M.verts)
    (hp : P.IsPath) (he : Even P.length) (ha : Alt M 0 P) :
    ∃ N : G.Subgraph, N.IsMatching ∧ N.edgeSet.ncard = M.edgeSet.ncard ∧ b ∉ N.verts ∧
      ∀ {u v}, s(u, v) ∉ P.edgeSet → (N.Adj u v ↔ M.Adj u v) := by
  cases P with
  | nil => exact ⟨M, hm, rfl, hr, fun _ ↦ Iff.rfl⟩
  | @cons x y b hxy p =>
    cases p with
    | nil => simp at he
    | @cons _ z _ hyz t =>
      obtain ⟨_, hA⟩ := alt_cons.mp ha
      obtain ⟨hzM, hT⟩ := alt_cons.mp hA
      obtain ⟨N, hN, hc, hz, frame⟩ := swap_two hm hr hxy (hzM.mpr (by decide))
      have hyt := ((Walk.cons_isPath_iff hyz t).mp hp.of_cons).2
      have atail : Alt N 0 t := by
        intro i hi
        have no (i : ℕ) : t.getVert i ≠ y := fun e ↦ hyt (e ▸ t.getVert_mem_support i)
        have away {u v : V} (hu : u ≠ y) (hv : v ≠ y) : s(u, v) ≠ s(r, y) ∧ s(u, v) ≠ s(y, z) := by
          constructor <;> intro eq
          all_goals
            have hit : y ∈ s(u, v) := by rw [eq]; simp
            exact (Sym2.mem_iff.mp hit).elim (fun h ↦ hu h.symm) (fun h ↦ hv h.symm)
        obtain ⟨aa, bb⟩ := away (no i) (no (i + 1))
        exact (frame aa bb).trans ((hT i hi).trans (by omega))
      have evenT : Even t.length := by
        rw [Nat.even_iff] at he ⊢; simp only [Walk.length_cons] at he; omega
      obtain ⟨L, hL, cL, hb, fr⟩ := flip_stem t hN hz hp.of_cons.of_cons evenT atail
      refine ⟨L, hL, cL.trans hc, hb, ?_⟩
      intro u v hout
      have no : s(u, v) ≠ s(r, y) ∧ s(u, v) ≠ s(y, z) ∧ s(u, v) ∉ t.edges := by
        simpa only [Walk.mem_edgeSet, Walk.edges_cons, List.mem_cons, not_or] using hout
      exact (fr no.2.2).trans (frame no.1 no.2.1)

/-- **Matching edge at the contracted vertex of a flower.** A surviving vertex is matched to
that vertex exactly when the stem is nonempty and the surviving vertex is the penultimate
vertex of the stem. Thus a flower with trivial stem contracts to an exposed vertex.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.3, 4.5 and 4.10, pp. 455–457](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=7). -/
theorem blossomContraction_adj_stem [Finite V] (hm : M.IsMatching) {r a b : V}
    (B : G.Walk a a) (P : G.Walk r b) (hf : IsMatchingFlower M B P)
    (x : ↥(B.toSubgraph.vertsᶜ : Set V)) :
    (blossomContraction M B).Adj (some x) none ↔ 0 < P.length ∧ (x : V) = P.penultimate := by
  obtain ⟨hB, hb, free, _, even, ha, _⟩ := hf
  rw [(blossomContraction_isMatching M hm hB hb).2.2]
  by_cases hn : 0 < P.length
  · have h := ha (P.length - 1) (by omega)
    rw [Nat.sub_add_cancel hn, P.getVert_length] at h
    have matched : M.Adj P.penultimate b := h.mpr (by have := Nat.even_iff.mp even; omega)
    exact ⟨fun e ↦ ⟨hn, hm.eq_of_adj_right e matched⟩, fun h ↦ h.2.symm ▸ matched⟩
  · have eq := (Walk.length_eq_zero_iff.mp (Nat.eq_zero_of_not_pos hn)).eq
    exact iff_of_false (fun e ↦ free (eq.symm ▸ e.snd_mem)) (fun h ↦ hn h.1)

/-- **Edmonds' blossom shrinking lemma.** For a matching $M$ in a finite simple graph, let a
blossom $B$ have an even alternating stem from a missed vertex to its base, disjoint from the
blossom except at its tip. Then $M$ is maximum exactly when its contraction is maximum in the
graph obtained by shrinking $B$.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§4.12, p. 458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=10). -/
theorem maximumMatching_iff_blossomContraction [Finite V] (hm : M.IsMatching) {r a b : V}
    (B : G.Walk a a) (P : G.Walk r b) (hf : IsMatchingFlower M B P) :
    IsMaximumMatching G M ↔ IsMaximumMatching _ (blossomContraction M B) := by
  obtain ⟨hB, hb, hr, hp, he, ha, meet⟩ := hf
  obtain ⟨hk, _, _⟩ := blossomContraction_isMatching M hm hB hb
  constructor
  · intro hmax; apply (max_iff_no_aug hk).mpr
    rintro ⟨s, t, q, aug⟩
    obtain ⟨w, hw, _⟩ := lift_aug hm hB hb q aug
    exact (max_iff_no_aug hm).mp hmax ⟨_, _, w, hw⟩
  · intro hmax
    obtain ⟨N, hn, size, free, frame⟩ := flip_stem P hm hr hp he (by simpa [Alt] using ha)
    have common {x y : V} (h : B.toSubgraph.Adj x y) : N.Adj x y ↔ M.Adj x y := by
      apply frame; intro hit
      have hP := Walk.adj_toSubgraph_iff_mem_edges.mpr (P.mem_edgeSet.mp hit)
      have hx : x ∈ P.toSubgraph.verts ∩ B.toSubgraph.verts := ⟨hP.fst_mem, h.fst_mem⟩
      have hy : y ∈ P.toSubgraph.verts ∩ B.toSubgraph.verts := ⟨hP.snd_mem, h.snd_mem⟩
      rw [meet] at hx hy; exact (B.toSubgraph.adj_sub h).ne
        ((Set.mem_singleton_iff.mp hx).trans (Set.mem_singleton_iff.mp hy).symm)
    have edges : N.edgeSet ∩ B.edgeSet = M.edgeSet ∩ B.edgeSet := by
      ext ⟨x, y⟩; rw [← B.edgeSet_toSubgraph]; change (_ ∧ _) ↔ _ ∧ _
      exact ⟨fun ⟨m, e⟩ ↦ ⟨(common e).mp m, e⟩, fun ⟨m, e⟩ ↦ ⟨(common e).mpr m, e⟩⟩
    have nb : IsMatchingBlossom N B := ⟨hB.1, by rw [edges]; exact hB.2⟩
    have base : IsBlossomBase N B b := ⟨hb.1, fun ⟨_, m, e⟩ ↦ hb.2 ⟨_,(common e).mp m, e⟩⟩
    have cM := blossomContraction_edge_count M hm hB
    have cN := blossomContraction_edge_count N hn nb
    have hnmax : IsMaximumMatching _ (blossomContraction N B) := by
      refine ⟨(blossomContraction_isMatching N hn nb base).1, ?_⟩
      intro T hmT; have := hmax.le_ncard hmT; omega
    have original := exposed_max hn nb base free hnmax
    exact ⟨hm, fun T hT ↦ (original.le_ncard hT).trans size.le⟩

open Classical in
/-- **Augmenting paths lift across a shrunken blossom.** In a finite simple graph with a
matching, a contracted augmenting path expands to an augmenting path between the corresponding
original endpoints, using the base for the new vertex. If the path avoids the new vertex its
vertex sequence is unchanged; in all cases the length increases by at most the cycle length.
No stem is required for this direction.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.8, 4.10 and 4.14, pp. 456–458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8), for expansion
through the odd circuit and retention of the attaching edge. -/
theorem lift_blossom_augmenting_walk [Fintype V] (hm : M.IsMatching) {a b : V} (B : G.Walk a a)
    (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    ∀ {s t} (p : (G.contractOutside D).Walk s t), IsAugmentingWalk K.edgeSet.toFinset p →
      ∃ q : G.Walk (f s) (f t), IsAugmentingWalk M.edgeSet.toFinset q ∧
        q.length ≤ p.length + B.length ∧ (none ∉ p.support → q.support = p.support.map f) := by
  intro D K f s t p hp
  have hk := (blossomContraction_isMatching M hm hB hb).1
  obtain ⟨q, hq, hl, avoid⟩ := lift_aug hm hB hb p ((aug_finset_iff hk p).mp hp)
  exact ⟨q,(aug_finset_iff hm q).mpr hq, hl, avoid⟩

-- Charge full scans (including a failed last comparison) rather than relying on early exits in
-- `find?` or `idxOf`. Ten cycle passes cover the index/length scans, the prefix and reversals,
-- dropping one endpoint and appending the emitted segment. Units are indexed vertex operations
-- and list-cell visits, not machine instructions. Row access and cycle-mark lookup are indexed.
private def extraWork {W : Type*} (cycleSize : ℕ) (rowLen : W → ℕ) (k : ℕ)
    (x y : Option W) : ℕ :=
  if special k x y then
    match x, y with
    | some w, none | none, some w => rowLen w + 10 * (cycleSize + 1)
    | _, _ => 0
  else 0

private def scanWork {W : Type*} (n : ℕ) (rowLen : W → ℕ) : ℕ → Option W → List (Option W) → ℕ
  | _, _, [] => 0
  | k, x, y :: ys => 6 + extraWork n rowLen k x y + scanWork n rowLen (k + 1) y ys

/-- **List-scan work for blossom expansion.** Count six units per contracted edge for the path
scan, ordinary output and splice, and one initial unit. At an unmatched boundary edge, also
charge a full scan of its outside endpoint's adjacency list and ten full cycle - list passes
(including endpoints) for finding the attachment, choosing and orienting the arc, and copying
it into the output. This upper charge assumes indexed adjacency rows and cycle - membership marks.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.8–4.10, pp. 456–457](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8), for retaining the circuit
to expand a contraction. The charge model is ours and is not in the source. -/
def blossomExpansionWork {W : Type*} (cycleSize : ℕ) (rowLen : W → ℕ) : List (Option W) → ℕ
  | [] => 1
  | x :: xs => 1 + scanWork cycleSize rowLen 0 x xs

private theorem scan_clean {W : Type*} (n : ℕ) (rowLen : W → ℕ) (ys : List (Option W)) :
    ∀ x k, none ∉ x :: ys → scanWork n rowLen k x ys = 6 * ys.length := by
  induction ys with
  | nil => intros; rfl
  | cons y ys ih =>
    rintro x k clean
    have ht : none ∉ y :: ys := fun h ↦ clean (List.mem_cons_of_mem _ h)
    rw [scanWork, ih y (k + 1) ht, List.length_cons]
    cases x <;> cases y <;> simp_all [extraWork, special]; omega

private theorem scan_bound {W : Type*} (n m : ℕ) (rowLen : W → ℕ) (hr : ∀ w, rowLen w ≤ m)
    (ys : List (Option W)) : ∀ x k, (x :: ys).Nodup →
      scanWork n rowLen k x ys ≤ 6 * ys.length + m + 10 * (n + 1) := by
  induction ys with
  | nil => intros; simp [scanWork]
  | cons y ys ih =>
    rintro x k hn
    have ht := (List.nodup_cons.mp hn).2
    have later := ih y (k + 1) ht
    rw [scanWork, List.length_cons]
    cases x with
    | none =>
      have clean := (List.nodup_cons.mp hn).1
      rw [scan_clean n rowLen ys y (k + 1) clean]
      cases y with
      | none => exact (clean List.mem_cons_self).elim
      | some w => have := hr w; simp [extraWork, special]; split <;> omega
    | some w =>
      cases y with
      | some v => simp [extraWork, special]; omega
      | none =>
        by_cases even : k % 2 = 0
        · have odd : (k + 1) % 2 = 1 := by omega
          have clean := (List.nodup_cons.mp ht).1
          have after : scanWork n rowLen (k + 1) none ys = 6 * ys.length := by
            cases ys with
            | nil => rfl
            | cons z zs =>
              rw [scanWork, scan_clean n rowLen zs z (k + 1 + 1) clean]
              simp [extraWork, special, odd]; omega
          rw [after]; have := hr w; simp [extraWork, special, even]; omega
        · simp [extraWork, special, even]; omega

open Classical in
/-- **Linear-time lifting of a specified augmenting path.** Given adjacency lists without
repetition and indexed marks for a finite blossom, the expansion routine returns the vertices
of an augmenting path of the original matching. It leaves an avoiding path unchanged under the
outside-vertex embedding and increases the length by at most the cycle length. For $n$ original
vertices its list-scan charge is at most $17n+21$, hence linear also in the input size $n+m$.
The cycle list is based at the blossom base; rotating the stored cycle and marking its vertices
require only linear preprocessing.

Source: J. Edmonds, *Paths, Trees, and Flowers*,
[§§4.8–4.10 and 4.14, pp. 456–458](https://resolve-he.cambridge.org/core/services/aop-cambridge-core/content/view/08B492B72322C4130AE800C0610E0E21/S0008414X00039419a.pdf/paths_trees_and_flowers.pdf#page=8), for
expanding through the stored circuit. The adjacency-list routine and its $17n+21$ bound are not
stated in the source and are proved here; the bound is on the list-scan charge
`blossomExpansionWork`, a cost model defined alongside the routine rather than derived from an
execution semantics. -/
theorem blossomExpansion_correct_linear [Fintype V] [DecidableEq V] (hm : M.IsMatching)
    {a b : V} (B : G.Walk a a) (hB : IsMatchingBlossom M B) (hb : IsBlossomBase M B b) :
    let D := B.toSubgraph.vertsᶜ
    let K := blossomContraction M B
    let f := Option.elim' b (Subtype.val : D → V)
    let C := B.rotate b (B.mem_verts_toSubgraph.mp hb.1)
    ∀ (row : D → List V) (flag : V → Bool), (∀ x y, y ∈ row x ↔ G.Adj x y) →
      (∀ x, (row x).Nodup) → (∀ y, flag y = true ↔ y ∈ B.toSubgraph.verts) →
      ∀ {s t} (p : (G.contractOutside D).Walk s t), IsAugmentingWalk K.edgeSet.toFinset p →
        (∃ q : G.Walk (f s) (f t), IsAugmentingWalk M.edgeSet.toFinset q ∧
          q.length ≤ p.length + B.length ∧ (none ∉ p.support → q.support = p.support.map f) ∧
          q.support = expandBlossomVertices b Subtype.val C.support row flag p.support) ∧
        blossomExpansionWork C.support.length (fun x ↦ (row x).length) p.support ≤
          17 * Fintype.card V + 21 := by
  intro D K f C row flag rows nodup flags s t p aug
  have hk := (blossomContraction_isMatching M hm hB hb).1
  have ac := (aug_finset_iff hk p).mp aug
  obtain ⟨q, hq, size, avoid, word⟩ := lift_render hm hB hb row flag rows flags p ac
  refine ⟨⟨q,(aug_finset_iff hm q).mpr hq, size, avoid, word⟩, ?_⟩
  have bound := scan_bound C.support.length (Fintype.card V) (fun x ↦ (row x).length)
    (fun x ↦ (nodup x).length_le_card) p.support.tail s 0 (p.cons_tail_support ▸ ac.1.support_nodup)
  have hC : C.support.length = B.length + 1 := by simp [C]
  have hBlen := hB.1.length_le_natCard
  have injective : Function.Injective f := by
    refine Option.injective_iff.mpr ⟨Subtype.val_injective, ?_⟩
    rintro ⟨x, hx⟩; exact x.property ((show (x : V) = b from hx).symm ▸ hb.1)
  have plen := ac.1.length_lt_natCard.trans_le (Nat.card_le_card_of_injective f injective)
  rw [Nat.card_eq_fintype_card] at plen hBlen
  have ht : p.support.tail.length = p.length := by simp
  conv_lhs => rw [← p.cons_tail_support]
  change 1 + scanWork C.support.length (fun x ↦ (row x).length) 0 s p.support.tail ≤ _
  omega

end MathlibExt.Combinatorics.Matching

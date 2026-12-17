/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.GraphSides
public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Moments

/-!
# The leaf law as a function of the graph

The odd-side sums that determine the leaf law (`leafLaw_eq_of_oddW`) can be read off the graph
of a tree: the side of an edge is the set of labels joined to a reference label by a walk
avoiding it. This reading is unchanged by renaming vertices injectively (fixing the leaves) and
depends on the edge list only through its multiset of unordered weighted edges. Hence two trees
whose renamed graphs have the same multiset of unordered weighted edges have the same leaf law.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {n : ℕ}

/- An edge as an unordered pair of endpoints with its weight. -/
def nz (e : BVert n × BVert n × ℝ) : Sym2 (BVert n) × ℝ := (s(e.1, e.2.1), e.2.2)

/-! ### No parallel edges -/

theorem nz_eq_endpoints {e x : BVert n × BVert n × ℝ} (h : nz e = nz x) :
    (e.1 = x.1 ∧ e.2.1 = x.2.1) ∨ (e.1 = x.2.1 ∧ e.2.1 = x.1) := by
  have := congrArg Prod.fst h
  simpa [nz, Sym2.eq_iff] using this

theorem nz_mk_eq_endpoints {u v u' v' : BVert n} {w w' : ℝ} (h : nz (u, v, w) = nz (u', v', w')) :
    (u = u' ∧ v = v') ∨ (u = v' ∧ v = u') := nz_eq_endpoints h

theorem nz_ne_of_endpoint {e x : BVert n × BVert n × ℝ} {P : BVert n → Prop} (hx1 : P x.1)
    (hx2 : P x.2.1) (he : ¬P e.1 ∨ ¬P e.2.1) : nz e ≠ nz x := by
  intro h
  rcases nz_eq_endpoints h with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rcases he with he | he
  · exact he (h1 ▸ hx1)
  · exact he (h2 ▸ hx2)
  · exact he (h1 ▸ hx2)
  · exact he (h2 ▸ hx1)

/- Distinct edges of a rooted subtree with distinct labels have distinct endpoint pairs. -/
theorem nodup_map_nz_rEdgesAt (pre : List Bool) (t : RTree (Fin n)) (hnd : (rlabels t).Nodup) :
    ((rEdgesAt pre t).map nz).Nodup := by
  induction t generalizing pre with
  | leaf j => simp [rEdgesAt]
  | node a l b r ihl ihr =>
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, -⟩ := hnd'
    -- an edge of a child subtree never shares both endpoints with an edge at the root
    have hroot : ∀ (c : Bool) (s : RTree (Fin n)) (x : BVert n × BVert n × ℝ)
        (w : ℝ) (v : BVert n), x ∈ rEdgesAt (pre ++ [c]) s → nz x ≠ nz (.inr pre, v, w) := by
      intro c s x w v hx
      exact (nz_ne_of_endpoint (P := (· ∈ vertsAt (pre ++ [c]) s)) (edge_mem_vertsAt hx).1
        (edge_mem_vertsAt hx).2 (Or.inl inr_self_not_mem_child)).symm
    simp only [rEdgesAt, List.map_cons, List.map_append, List.nodup_cons, List.mem_cons,
      List.mem_append, List.mem_map, not_or, not_exists, not_and]
    refine ⟨⟨?_, fun x hx h => hroot false l x a _ hx h,
      fun x hx h => hroot true r x a _ hx h⟩,
      ⟨fun x hx h => hroot false l x b _ hx h, fun x hx h => hroot true r x b _ hx h⟩,
      List.nodup_append.mpr ⟨ihl _ hndl, ihr _ hndr, ?_⟩⟩
    · refine nz_ne_of_endpoint (P := (· ≠ rootVert (pre ++ [false]) l)) ?_ ?_ (Or.inr (by simp))
      · intro h; exact inr_self_not_mem_child (h ▸ rootVert_mem_vertsAt (pre ++ [false]) l)
      · intro h
        exact vertsAt_disjoint hnd (h ▸ rootVert_mem_vertsAt (pre ++ [false]) l)
          (rootVert_mem_vertsAt _ _)
    · intro u hu v hv huv
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
      obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
      exact nz_ne_of_endpoint (P := (· ∈ vertsAt (pre ++ [true]) r)) (edge_mem_vertsAt hy).1
        (edge_mem_vertsAt hy).2
        (Or.inl fun h => vertsAt_disjoint hnd (edge_mem_vertsAt hx).1 h) huv

/- Distinct edges of an unrooted tree with distinct labels have distinct endpoint pairs. -/
theorem nodup_map_nz_uEdgesG {T : UTree (Fin n)} (hnd : T.labels.Nodup) :
    ((uEdgesG T).map nz).Nodup := by
  have h := twoSides_left hnd
  simp only [uEdgesG, List.map_cons, List.map_append, List.nodup_cons, List.mem_append,
    List.mem_map, not_or, not_exists, not_and]
  refine ⟨⟨fun x hx hxe => ?_, fun x hx hxe => ?_⟩,
    List.nodup_append.mpr ⟨nodup_map_nz_rEdgesAt _ _ h.nd_t, nodup_map_nz_rEdgesAt _ _ h.nd_o,
      ?_⟩⟩
  · exact nz_ne_of_endpoint (P := (· ∈ vertsAt [false] T.left)) (edge_mem_vertsAt hx).1
      (edge_mem_vertsAt hx).2 (Or.inr fun h' => h.disj _ h' (rootVert_mem_vertsAt _ _)) hxe.symm
  · exact nz_ne_of_endpoint (P := (· ∈ vertsAt [true] T.right)) (edge_mem_vertsAt hx).1
      (edge_mem_vertsAt hx).2 (Or.inl fun h' => h.disj _ (rootVert_mem_vertsAt _ _) h') hxe.symm
  · intro u hu v hv huv
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hu
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hv
    exact nz_ne_of_endpoint (P := (· ∈ vertsAt [true] T.right)) (edge_mem_vertsAt hy).1
      (edge_mem_vertsAt hy).2 (Or.inl fun h' => h.disj _ (edge_mem_vertsAt hx).1 h') huv

/-! ### Odd-side sums read off the graph -/

open Classical in
/- The labels joined to `i₀` by a walk avoiding the edge with endpoints `a`, `b`. -/
noncomputable def gSide (E : List (BVert n × BVert n × ℝ)) (a b : BVert n) (i₀ : Fin n) :
    Finset (Fin n) :=
  Finset.univ.filter fun i => Reach E a b (.inl i) (.inl i₀)

/- The total weight of the edges of `E` whose side, read off the graph, meets `A` oddly. -/
noncomputable def gW (E : List (BVert n × BVert n × ℝ)) (i₀ : Fin n) (A : Finset (Fin n)) : ℝ :=
  (E.map fun e => if Odd (A ∩ gSide E e.1 e.2.1 i₀).card then e.2.2 else 0).sum

theorem sum_map_eq_of_forall₂ {α β : Type*} {R : α → β → Prop} {l₁ : List α} {l₂ : List β}
    (h : List.Forall₂ R l₁ l₂) {f : α → ℝ} {g : β → ℝ} (hfg : ∀ x y, R x y → f x = g y) :
    (l₁.map f).sum = (l₂.map g).sum := by
  induction h with
  | nil => rfl
  | cons hxy _ ih => simp [hfg _ _ hxy, ih]

theorem odd_card_inter_compl_iff {A s : Finset (Fin n)} (hA : Even A.card) :
    Odd (A ∩ (Finset.univ \ s)).card ↔ Odd (A ∩ s).card := by
  have h1 : A ∩ (Finset.univ \ s) = A \ s := by ext; simp
  have h2 : (A \ s).card + (A ∩ s).card = A.card := Finset.card_sdiff_add_card_inter A s
  rw [h1]
  constructor <;> intro h
  · by_contra h'
    rw [Nat.not_odd_iff_even] at h'
    exact Nat.not_even_iff_odd.mpr (h2 ▸ h.add_even h') hA
  · by_contra h'
    rw [Nat.not_odd_iff_even] at h'
    exact Nat.not_even_iff_odd.mpr (h2 ▸ h'.add_odd h) hA

/- For a tree with distinct labels covering `Fin n`, the odd-side sums read off its graph are
its odd-side sums, for every even-size `A`. -/
theorem gW_uEdgesG {T : UTree (Fin n)} (hnd : T.labels.Nodup) (hL : ∀ i : Fin n, i ∈ T.labels)
    (i₀ : Fin n) {A : Finset (Fin n)} (hA : Even A.card) :
    gW (uEdgesG T) i₀ A = oddW (utreeEdges T) A := by
  unfold gW oddW
  refine sum_map_eq_of_forall₂ (forall₂_uEdgesG hnd) fun e s ⟨hw, hR⟩ => ?_
  have hside : gSide (uEdgesG T) e.1 e.2.1 i₀ =
      if i₀ ∈ s.1 then s.1 else Finset.univ \ s.1 := by
    ext i
    simp only [gSide, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hR i i₀ (hL i) (hL i₀)]
    split_ifs with h
    · simp [h]
    · simp [h]
  rw [hside, hw]
  by_cases h : i₀ ∈ s.1
  · simp only [h, ite_true]
  · simp only [h, ite_false, odd_card_inter_compl_iff hA]

/-! ### Renaming vertices -/

/- Rename the endpoints of an edge. -/
def relabel (ψ : BVert n → BVert n) (e : BVert n × BVert n × ℝ) : BVert n × BVert n × ℝ :=
  (ψ e.1, ψ e.2.1, e.2.2)

/- Renaming vertices injectively, fixing the leaves, keeps the sides read off the graph. -/
theorem reach_relabel_iff {E : List (BVert n × BVert n × ℝ)} {ψ : BVert n → BVert n}
    (hinj : Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts E)) (hleaf : ∀ i, ψ (.inl i) = .inl i)
    {a b : BVert n} (ha : a ∈ edgeVerts E) (hb : b ∈ edgeVerts E) (i j : Fin n) :
    Reach (E.map (relabel ψ)) (ψ a) (ψ b) (.inl i) (.inl j) ↔ Reach E a b (.inl i) (.inl j) := by
  set D := Set.range Sum.inl ∪ edgeVerts E
  have hD : edgeVerts E ⊆ D := Set.subset_union_right
  constructor
  · intro h
    have hleft : ∀ v ∈ D, Function.invFunOn ψ D (ψ v) = v :=
      fun v hv => hinj.leftInvOn_invFunOn hv
    have hD' : edgeVerts (E.map (relabel ψ)) ⊆ ψ '' D := by
      rintro v ⟨e', he', hv⟩
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      rcases hv with rfl | rfl
      · exact ⟨e.1, hD ⟨e, he, Or.inl rfl⟩, rfl⟩
      · exact ⟨e.2.1, hD ⟨e, he, Or.inr rfl⟩, rfl⟩
    have hmap : ∀ e' ∈ E.map (relabel ψ),
        (Function.invFunOn ψ D e'.1, Function.invFunOn ψ D e'.2.1, e'.2.2) ∈ E ∨
          (Function.invFunOn ψ D e'.2.1, Function.invFunOn ψ D e'.1, e'.2.2) ∈ E := by
      intro e' he'
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp he'
      left
      simp only [relabel]
      rw [hleft _ (hD ⟨e, he, Or.inl rfl⟩), hleft _ (hD ⟨e, he, Or.inr rfl⟩)]
      exact he
    have h2 := reach_map hD' (Function.invFunOn_injOn_image ψ D) hmap
      ⟨a, hD ha, rfl⟩ ⟨b, hD hb, rfl⟩ h
    have hl : ∀ k : Fin n, Function.invFunOn ψ D (.inl k) = .inl k := fun k => by
      have := hleft _ (show (Sum.inl k : BVert n) ∈ D from Or.inl ⟨k, rfl⟩)
      rwa [hleaf] at this
    rwa [hleft _ (hD ha), hleft _ (hD hb), hl, hl] at h2
  · intro h
    have h2 := reach_map hD hinj (fun e he => Or.inl (List.mem_map_of_mem he)) (hD ha) (hD hb) h
    rwa [hleaf, hleaf] at h2

theorem gW_relabel {E : List (BVert n × BVert n × ℝ)} {ψ : BVert n → BVert n}
    (hinj : Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts E)) (hleaf : ∀ i, ψ (.inl i) = .inl i)
    (i₀ : Fin n) (A : Finset (Fin n)) : gW (E.map (relabel ψ)) i₀ A = gW E i₀ A := by
  unfold gW
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun e he => ?_
  have hside : gSide (E.map (relabel ψ)) (ψ e.1) (ψ e.2.1) i₀ = gSide E e.1 e.2.1 i₀ := by
    ext i
    simp only [gSide, Finset.mem_filter, Finset.mem_univ, true_and]
    exact reach_relabel_iff hinj hleaf ⟨e, he, Or.inl rfl⟩ ⟨e, he, Or.inr rfl⟩ i i₀
  simp only [Function.comp, relabel, hside]

/-! ### Dependence on the multiset of unordered edges -/

theorem adj_iff_nz {E : List (BVert n × BVert n × ℝ)} {u v : BVert n} :
    Adj E u v ↔ ∃ w, (s(u, v), w) ∈ E.map nz := by
  constructor
  · rintro ⟨w, h | h⟩
    · exact ⟨w, List.mem_map.mpr ⟨_, h, rfl⟩⟩
    · exact ⟨w, List.mem_map.mpr ⟨_, h, by simp [nz, Sym2.eq_swap]⟩⟩
  · rintro ⟨w, h⟩
    obtain ⟨e, he, hez⟩ := List.mem_map.mp h
    have h1 : s(e.1, e.2.1) = s(u, v) := congrArg Prod.fst hez
    have h2 : e.2.2 = w := congrArg Prod.snd hez
    rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨w, Or.inl (h2 ▸ he)⟩
    · exact ⟨w, Or.inr (h2 ▸ he)⟩

theorem reach_eq_of_nz {E₁ E₂ : List (BVert n × BVert n × ℝ)}
    (h : (E₁.map nz : Multiset (Sym2 (BVert n) × ℝ)) =
      (E₂.map nz : Multiset (Sym2 (BVert n) × ℝ))) : Reach E₁ = Reach E₂ := by
  have hmem : ∀ x, x ∈ E₁.map nz ↔ x ∈ E₂.map nz := fun x => by
    rw [← Multiset.mem_coe, ← Multiset.mem_coe, h]
  have hadj : ∀ u v, Adj E₁ u v ↔ Adj E₂ u v := fun u v => by
    simp only [adj_iff_nz, hmem]
  funext a b
  have : AdjAvoid E₁ a b = AdjAvoid E₂ a b := by
    funext u v; simp only [AdjAvoid, hadj]
  simp only [Reach, this]

/- The odd-side sums read off the graph depend only on the multiset of unordered weighted
edges. -/
theorem gW_eq_of_nz {E₁ E₂ : List (BVert n × BVert n × ℝ)}
    (h : (E₁.map nz : Multiset (Sym2 (BVert n) × ℝ)) =
      (E₂.map nz : Multiset (Sym2 (BVert n) × ℝ))) (i₀ : Fin n) (A : Finset (Fin n)) :
    gW E₁ i₀ A = gW E₂ i₀ A := by
  have hR := reach_eq_of_nz h
  have hS : ∀ a b, gSide E₁ a b i₀ = gSide E₂ a b i₀ := fun a b => by
    ext i; simp only [gSide, Finset.mem_filter, Finset.mem_univ, true_and, hR]
  -- the summand as a function of the unordered edge
  set G : Sym2 (BVert n) × ℝ → ℝ := fun x =>
    if Odd (A ∩ Sym2.lift ⟨fun a b => gSide E₂ a b i₀, fun a b => by
      ext i; simp only [gSide, Finset.mem_filter, Finset.mem_univ, true_and]
      exact reach_swap⟩ x.1).card then x.2 else 0
  have hG : ∀ (E : List (BVert n × BVert n × ℝ)), (∀ a b, gSide E a b i₀ = gSide E₂ a b i₀) →
      gW E i₀ A = ((E.map nz).map G).sum := by
    intro E hE
    unfold gW
    rw [List.map_map]
    congr 1
    refine List.map_congr_left fun e _ => ?_
    simp only [Function.comp, G, nz, Sym2.lift_mk, hE]
    rfl
  rw [hG E₁ hS, hG E₂ (fun _ _ => rfl)]
  have := congrArg (fun m : Multiset (Sym2 (BVert n) × ℝ) => (m.map G).sum) h
  simpa using this

/-! ### The leaf law from the renamed graph -/

/- **Renamed graphs with the same unordered weighted edges give the same leaf law.** For two
unrooted trees on `Fin n` (`n ≥ 1`) with nonnegative branch lengths, distinct labels covering
`Fin n`, and vertex renamings injective on their vertices and fixing the leaves, if the renamed
edge lists have the same multiset of unordered weighted edges then the leaf laws agree. -/
theorem leafLaw_eq_of_relabel {T T' : UTree (Fin n)} (i₀ : Fin n)
    (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hT' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w)
    (hnd : T.labels.Nodup) (hnd' : T'.labels.Nodup) (hL : ∀ i : Fin n, i ∈ T.labels)
    (hL' : ∀ i : Fin n, i ∈ T'.labels) {ψ ψ' : BVert n → BVert n}
    (hinj : Set.InjOn ψ (Set.range Sum.inl ∪ edgeVerts (uEdgesG T)))
    (hinj' : Set.InjOn ψ' (Set.range Sum.inl ∪ edgeVerts (uEdgesG T')))
    (hleaf : ∀ i, ψ (.inl i) = .inl i) (hleaf' : ∀ i, ψ' (.inl i) = .inl i)
    (hcode : (((uEdgesG T).map (relabel ψ)).map nz : Multiset (Sym2 (BVert n) × ℝ)) =
      (((uEdgesG T').map (relabel ψ')).map nz : Multiset (Sym2 (BVert n) × ℝ))) :
    leafLaw T = leafLaw T' := by
  refine leafLaw_eq_of_oddW hT hT' hnd hnd' hL hL' fun A hA => ?_
  rw [← gW_uEdgesG hnd hL i₀ hA, ← gW_uEdgesG hnd' hL' i₀ hA, ← gW_relabel hinj hleaf,
    ← gW_relabel hinj' hleaf']
  exact gW_eq_of_nz hcode i₀ A

/-! ### Vertex names -/

/- The vertices of an unrooted tree. -/
def vertsU (T : UTree (Fin n)) : List (BVert n) := vertsAt [false] T.left ++ vertsAt [true] T.right

theorem edgeVerts_uEdgesG_subset (T : UTree (Fin n)) :
    edgeVerts (uEdgesG T) ⊆ {v | v ∈ vertsU T} := by
  rintro v ⟨e, he, hv⟩
  simp only [uEdgesG, List.mem_cons, List.mem_append] at he
  simp only [Set.mem_ofPred_eq, vertsU, List.mem_append]
  rcases he with rfl | he | he
  · rcases hv with rfl | rfl
    · exact Or.inl (rootVert_mem_vertsAt _ _)
    · exact Or.inr (rootVert_mem_vertsAt _ _)
  · rcases hv with rfl | rfl
    · exact Or.inl (edge_mem_vertsAt he).1
    · exact Or.inl (edge_mem_vertsAt he).2
  · rcases hv with rfl | rfl
    · exact Or.inr (edge_mem_vertsAt he).1
    · exact Or.inr (edge_mem_vertsAt he).2

theorem rlabels_node (a : ℝ) (l : RTree (Fin n)) (b : ℝ) (r : RTree (Fin n)) :
    rlabels (.node a l b r) = rlabels l ++ rlabels r := leaves_node_map_fst a l b r

theorem rlabels_length_pos (t : RTree (Fin n)) : 0 < (rlabels t).length := by
  induction t with
  | leaf _ => simp [rlabels, RTree.leaves]
  | node a l b r ihl _ => rw [rlabels_node, List.length_append]; omega

theorem length_lt_of_inr_mem_vertsAt {pre q : List Bool} {t : RTree (Fin n)}
    (h : Sum.inr q ∈ vertsAt pre t) : q.length < pre.length + (rlabels t).length := by
  induction t generalizing pre with
  | leaf j => simp [vertsAt] at h
  | node a l b r ihl ihr =>
    have hl := rlabels_length_pos l
    have hr := rlabels_length_pos r
    rw [rlabels_node, List.length_append]
    simp only [vertsAt, List.mem_cons, Sum.inr.injEq, List.mem_append] at h
    rcases h with rfl | h | h
    · omega
    · have := ihl h; simp only [List.length_append, List.length_singleton] at this; omega
    · have := ihr h; simp only [List.length_append, List.length_singleton] at this; omega

/- Internal vertex names of an unrooted tree on `n` labels have length at most `n`. -/
theorem length_le_of_inr_mem_vertsU {T : UTree (Fin n)} (hnd : T.labels.Nodup)
    (hL : ∀ i : Fin n, i ∈ T.labels) {q : List Bool} (h : Sum.inr q ∈ vertsU T) :
    q.length ≤ n := by
  have hn : T.labels.length = n := by
    have := List.toFinset_card_of_nodup hnd
    rw [show T.labels.toFinset = Finset.univ from Finset.eq_univ_of_forall
      fun i => List.mem_toFinset.mpr (hL i), Finset.card_univ, Fintype.card_fin] at this
    exact this.symm
  have hsum : (rlabels T.left).length + (rlabels T.right).length = T.labels.length := by
    rw [labels_eq, List.length_append]
  have hl := rlabels_length_pos T.left
  have hr := rlabels_length_pos T.right
  simp only [vertsU, List.mem_append] at h
  rcases h with h | h
  · have := length_lt_of_inr_mem_vertsAt h
    simp only [List.length_singleton] at this; omega
  · have := length_lt_of_inr_mem_vertsAt h
    simp only [List.length_singleton] at this; omega

theorem length_vertsAt (pre : List Bool) (t : RTree (Fin n)) :
    (vertsAt pre t).length = 2 * (rlabels t).length - 1 := by
  induction t generalizing pre with
  | leaf j => simp [vertsAt, rlabels, RTree.leaves]
  | node a l b r ihl ihr =>
    have hl := rlabels_length_pos l
    have hr := rlabels_length_pos r
    simp only [vertsAt, List.length_cons, List.length_append, ihl, ihr, rlabels_node]
    omega

theorem length_vertsU_le (T : UTree (Fin n)) : (vertsU T).length ≤ 2 * T.labels.length := by
  simp only [vertsU, List.length_append, length_vertsAt]
  rw [labels_eq, List.length_append]
  omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted

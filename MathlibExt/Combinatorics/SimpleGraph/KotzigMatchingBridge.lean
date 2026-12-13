/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Tutte
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Ring.Nat

/-!
# Kotzig's bridge in a unique perfect matching

We use Tutte's theorem on induced graphs. A tight packing of separated odd vertex
sets forces the matching to assign a different separator vertex to each odd set.
Take a largest possible separator. If an island cannot expose a prescribed vertex,
Tutte's theorem on its remainder supplies a larger separator, a contradiction. If all
islands had another attaching edge, a cyclic reassignment would give a second perfect
matching. An island with just one attaching edge instead exhibits the required bridge.

A separate finite verifier checks odd cuts as it removes matched vertex pairs. The
search takes the first available cut: it need not backtrack, because every perfect
matching must use that edge. The search enumerates subsets and is not a claim about
optimal recognition complexity.
-/
namespace SimpleGraph.MatchingBridge
open Finset Function
variable {V : Type*} (G : SimpleGraph V)

private def Valid (s : Finset V) (f : V → V) := ∀ x ∈ s, f x ∈ s ∧ G.Adj x (f x) ∧ f (f x) = x
private def Rigid (s : Finset V) (f : V → V) := ∀ g, Valid G s g → ∀ x ∈ s, g x = f x
private def subgraph (f : V → V) (h : ∀ x, G.Adj x (f x)) (inv : Involutive f) : G.Subgraph where
  verts := Set.univ
  Adj x y := f x = y
  adj_sub := by rintro x y rfl; exact h x
  edge_vert := by simp
  symm := ⟨by rintro x y rfl; exact inv x⟩
private lemma sub_perfect (f : V → V) (h inv) : (subgraph G f h inv).IsPerfectMatching := by
  rw [Subgraph.isPerfectMatching_iff]
  exact fun x => ⟨f x, rfl, fun w e => (show f x = w from e).symm⟩
private noncomputable def partner {M : G.Subgraph} (pm : M.IsPerfectMatching) (x : V) :=
  ((Subgraph.isPerfectMatching_iff.mp pm x).exists).choose
private lemma partner_adj {M : G.Subgraph} (pm : M.IsPerfectMatching) (x : V) :
    M.Adj x (partner G pm x) :=
  ((Subgraph.isPerfectMatching_iff.mp pm x).exists).choose_spec
private lemma partner_inv {M : G.Subgraph} (pm : M.IsPerfectMatching) : Involutive (partner G pm) :=
  fun x => (Subgraph.isPerfectMatching_iff.mp pm _).unique (partner_adj ..)
    (partner_adj G pm x).symm
private lemma graph_partner {M : G.Subgraph} (pm : M.IsPerfectMatching) :
    subgraph G (partner G pm) (fun x => M.adj_sub (partner_adj G pm x)) (partner_inv G pm) = M := by
  apply Subgraph.ext; · ext x; simp [subgraph, pm.2 x]
  funext x y; apply propext; change (partner G pm x = y) ↔ _
  exact ⟨fun e => e ▸ partner_adj G pm x,
    fun e => (Subgraph.isPerfectMatching_iff.mp pm x).unique (partner_adj ..) e⟩
private lemma valid_iff (s : Finset V) :
    (∃ f, Valid G s f) ↔ ∃ M : (G.induce (s : Set V)).Subgraph, M.IsPerfectMatching := by
  classical
  constructor
  · rintro ⟨f, h⟩; let F (x : s) : s := ⟨f x.val, (h x.val x.prop).1⟩
    exact ⟨_, sub_perfect (G.induce (s : Set V)) F (fun x => (h x.val x.prop).2.1)
      (fun x => Subtype.ext (h x.val x.prop).2.2)⟩
  · rintro ⟨M, pm⟩; let F := partner (G.induce (s : Set V)) pm
    let f (x : V) := if m : x ∈ s then (F ⟨x, m⟩).val else x
    refine ⟨f, fun x m => ?_⟩; have inv := congrArg Subtype.val (partner_inv _ pm ⟨x, m⟩)
    have atU (u : s) : f u.val = (F u).val := by simp [f, u.prop]
    rw [atU ⟨x, m⟩, atU (F ⟨x, m⟩)]; exact ⟨(F _).prop, M.adj_sub (partner_adj _ pm ⟨x, m⟩), inv⟩
private lemma valid_even (s : Finset V) (f) (h : Valid G s f) : Even s.card := by
  obtain ⟨M, pm⟩ := (valid_iff G s).mp ⟨f, h⟩; simpa using pm.even_card

-- Odd islands remain sealed except for neighbors in the separator. Maximality of
-- the separator will ensure that any chosen vertex of an island can be exposed.
private structure Packing (U S : Finset V) (F : Finset (Finset V)) : Prop where
  sep_sub : S ⊆ U
  sub : ∀ A ∈ F, A ⊆ U
  avoid : ∀ A ∈ F, Disjoint A S
  odd : ∀ A ∈ F, Odd A.card
  dis : ∀ A ∈ F, ∀ B ∈ F, A ≠ B → Disjoint A B
  closed : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ U, y ∉ S → G.Adj x y → y ∈ A

private lemma pieces (U : Finset V) (T : Set U) :
    ∃ S F, Packing G U S F ∧ S.card = T.ncard ∧
      F.card = ((⊤ : (G.induce (U : Set V)).Subgraph).deleteVerts T).coe.oddComponents.ncard ∧
      (Odd F.card ↔ Odd (U.card - S.card)) := by
  classical
  let K := ((⊤ : (G.induce (U : Set V)).Subgraph).deleteVerts T).coe
  let W := ((⊤ : (G.induce (U : Set V)).Subgraph).deleteVerts T).verts
  let val (w : W) : V := w.val.val
  have inj : Injective val := fun _ _ e => Subtype.ext (Subtype.ext e)
  let S := T.toFinset.image Subtype.val
  have sm (u : U) : u.val ∈ S ↔ u ∈ T := by simp [S]
  have subS : S ⊆ U := by intro x m; obtain ⟨u, _, rfl⟩ := mem_image.mp m; exact u.prop
  have sc : S.card = T.ncard := by
    rw [card_image_of_injective _ Subtype.val_injective, ← Set.ncard_eq_toFinset_card']
  let block (c : K.ConnectedComponent) := c.supp.toFinset.image val
  have bm {c : K.ConnectedComponent} {w : W} : val w ∈ block c ↔ w ∈ c.supp := by
    simp [block, inj.eq_iff]
  have bc (c : K.ConnectedComponent) : (block c).card = c.supp.ncard := by
    rw [card_image_of_injective _ inj, ← Set.ncard_eq_toFinset_card']
  have bi : Injective block := by
    intro c d eq; obtain ⟨x, m⟩ := c.nonempty_supp
    exact ConnectedComponent.eq_of_common_vertex m (bm.mp (eq ▸ bm.mpr m))
  let F := K.oddComponents.toFinset.image block
  have fc : F.card = K.oddComponents.ncard := by
    rw [card_image_of_injective _ bi, ← Set.ncard_eq_toFinset_card']
  have members {A} (m : A ∈ F) : ∃ c ∈ K.oddComponents, block c = A := by simpa [F] using m
  have repr {x c} (m : x ∈ block c) : ∃ w : W, val w = x ∧ w ∈ c.supp := by
    obtain ⟨w, h, rfl⟩ := mem_image.mp m; exact ⟨w, rfl, Set.mem_toFinset.mp h⟩
  have exc (w : W) : w.val ∉ T := w.prop.2
  have Wcard : Nat.card W = U.card - S.card := by
    have e : W ≃ {u : U // u ∉ T} := {
      toFun := fun w => ⟨w.val, exc w⟩
      invFun := fun w => ⟨w.val, Set.mem_univ _, w.prop⟩
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
    have count : Nat.card {u : U // u ∉ T} = (Tᶜ : Set U).ncard := Nat.card_coe_set_eq (Tᶜ : Set U)
    rw [Nat.card_congr e, count, Set.ncard_compl, sc, Nat.card_eq_fintype_card, Fintype.card_coe]
  refine ⟨S, F, ⟨subS, ?_, ?_, ?_, ?_, ?_⟩, sc, fc, ?_⟩
  · intro A m x xm; obtain ⟨c, _, rfl⟩ := members m; obtain ⟨w, rfl, _⟩ := repr xm; exact w.val.prop
  · intro A m; obtain ⟨c, _, rfl⟩ := members m; apply Finset.disjoint_left.mpr; intro x xm xs
    obtain ⟨w, rfl, _⟩ := repr xm; exact exc w ((sm _).mp xs)
  · intro A m; obtain ⟨c, odd, rfl⟩ := members m; rw [bc]; exact odd
  · intro A m B n ne; obtain ⟨c, _, rfl⟩ := members m; obtain ⟨d, _, rfl⟩ := members n
    apply Finset.disjoint_left.mpr; intro x xm xn; obtain ⟨w, rfl, k⟩ := repr xm
    exact ne (congrArg block (ConnectedComponent.eq_of_common_vertex k (bm.mp xn)))
  · intro A m x xm y yu ys adj; obtain ⟨c, _, rfl⟩ := members m; obtain ⟨w, rfl, k⟩ := repr xm
    let t : W := ⟨⟨y, yu⟩, ⟨Set.mem_univ _, fun h => ys ((sm _).mpr h)⟩⟩
    have edge : K.Adj w t := ⟨w.prop, t.prop, adj⟩
    exact bm.mpr (c.mem_supp_of_adj_mem_supp k edge)
  · rw [fc, ← Wcard]; exact odd_ncard_oddComponents K

variable [DecidableEq V]
private lemma refine_pack {U S F A v T H} (p : Packing G U S F) (am : A ∈ F) (vm : v ∈ A)
    (q : Packing G (A.erase v) T H) : Packing G U (S ∪ insert v T) (F.erase A ∪ H) := by
  have ts : insert v T ⊆ A := insert_subset vm (q.sep_sub.trans (erase_subset ..))
  have as_ := p.avoid A am
  have inA {B} (m : B ∈ H) : B ⊆ A := (q.sub B m).trans (erase_subset ..)
  have old {B} (m : B ∈ F.erase A) := p.dis B (mem_erase.mp m).2 A am (mem_erase.mp m).1
  refine ⟨union_subset p.sep_sub (ts.trans (p.sub A am)), ?_, ?_, ?_, ?_, ?_⟩
  · intro B m; rcases mem_union.mp m with b | b
    · exact p.sub _ (mem_of_mem_erase b)
    · exact (inA b).trans (p.sub A am)
  · intro B m; rw [Finset.disjoint_union_right]; rcases mem_union.mp m with b | b
    · exact ⟨p.avoid _ (mem_of_mem_erase b), (old b).mono_right ts⟩
    · refine ⟨as_.mono_left (inA b), Finset.disjoint_left.mpr ?_⟩; intro x bx xvt
      rcases mem_insert.mp xvt with rfl | xt
      · exact (mem_erase.mp (q.sub B b bx)).1 rfl
      · exact Finset.disjoint_left.mp (q.avoid _ b) bx xt
  · intro B m; rcases mem_union.mp m with b | b
    · exact p.odd _ (mem_of_mem_erase b)
    · exact q.odd _ b
  · intro B bm C cm ne; rcases mem_union.mp bm with b | b <;> rcases mem_union.mp cm with c | c
    · exact p.dis _ (mem_of_mem_erase b) _ (mem_of_mem_erase c) ne
    · exact (old b).mono_right (inA c)
    · exact ((old c).mono_right (inA b)).symm
    · exact q.dis _ b _ c ne
  · intro B bm x bx y yu no e; have ys : y ∉ S := fun m => no (mem_union_left _ m)
    rcases mem_union.mp bm with b | b
    · exact p.closed _ (mem_of_mem_erase b) _ bx _ yu ys e
    · have ya := p.closed A am _ (inA b bx) _ yu ys e
      exact q.closed _ b _ bx _
        (mem_erase.mpr ⟨fun h => no (mem_union_right _ (mem_insert.mpr (Or.inl h))), ya⟩)
        (fun m => no (mem_union_right _ (mem_insert_of_mem m))) e

private lemma maximal_islands [Fintype V] [Nonempty V] {f : V → V} (h : Valid G univ f) :
    ∃ S F, S.Nonempty ∧ Packing G univ S F ∧ S.card ≤ F.card ∧
      ∀ A ∈ F, ∀ v ∈ A, ∃ g, Valid G (A.erase v) g := by
  classical
  let feasible (S : Finset V) := ∃ F, Packing G univ S F ∧ S.card ≤ F.card
  let pool := univ.filter feasible
  obtain ⟨r⟩ := ‹Nonempty V›
  let T : Set (univ : Finset V) := {⟨r, mem_univ _⟩}
  obtain ⟨S₀, F₀, P₀, size, _, par⟩ := pieces G (univ : Finset V) T
  have one : S₀.card = 1 := by simpa [T] using size
  have ev := valid_even G _ f h; obtain ⟨k, hk⟩ := ev
  have odd : Odd F₀.card := par.mpr ⟨k - 1, by have := card_le_card P₀.sep_sub; omega⟩
  have start : S₀ ∈ pool := mem_filter.mpr ⟨mem_univ _, F₀, P₀, by rw [one]; exact odd.pos⟩
  obtain ⟨S, sm, best⟩ := pool.exists_max_image Finset.card ⟨S₀, start⟩
  obtain ⟨F, P, le⟩ := (mem_filter.mp sm).2
  refine ⟨S, F, card_pos.mp (by have := best S₀ start; omega), P, le, ?_⟩
  intro A am v vm; by_contra fail
  have no := (valid_iff G (A.erase v)).not.mp fail
  rw [tutte] at no; push Not at no; obtain ⟨T, bad⟩ := no
  obtain ⟨B, H, Q, bc, hc, parity⟩ := pieces G (A.erase v) T
  have more : B.card < H.card := by rw [bc, hc]; exact bad
  have sizeA := card_erase_add_one vm; obtain ⟨k, ok⟩ := P.odd A am
  have bnd := card_le_card Q.sep_sub
  have gap : B.card + 2 ≤ H.card := by
    by_contra! hj; have same : H.card = B.card + 1 := by omega
    simp only [Nat.odd_iff] at parity; omega
  have fresh : v ∉ B := fun m => (mem_erase.mp (Q.sep_sub m)).1 rfl
  have dj : Disjoint S (insert v B) := (P.avoid A am).symm.mono_right
    (insert_subset vm (Q.sep_sub.trans (erase_subset ..)))
  have sep : Disjoint (F.erase A) H := by
    apply Finset.disjoint_left.mpr; intro C cm ch; obtain ⟨w, wm⟩ := card_pos.mp (Q.odd C ch).pos
    exact Finset.disjoint_left.mp (P.dis C (mem_erase.mp cm).2 A am (mem_erase.mp cm).1) wm
      (mem_of_mem_erase (Q.sub C ch wm))
  have grow := refine_pack G P am vm Q
  have s' := card_union_of_disjoint dj; rw [card_insert_of_notMem fresh] at s'
  have f' := card_union_of_disjoint sep; have erase := card_erase_add_one am
  have newMem : S ∪ insert v B ∈ pool := mem_filter.mpr ⟨mem_univ _, _, grow, by omega⟩
  have := best _ newMem; omega

omit [DecidableEq V] in
private lemma exit {U S : Finset V} {F : Finset (Finset V)} (P : Packing G U S F)
    {f} (h : Valid G U f) {A} (am : A ∈ F) :
    ∃ v ∈ A, f v ∈ S := by
  by_contra! no; apply (Nat.not_even_iff_odd.mpr (P.odd A am)); apply valid_even G A f
  intro x xm; obtain ⟨m, e, i⟩ := h _ (P.sub _ am xm)
  exact ⟨P.closed _ am _ xm _ m (no _ xm) e, e, i⟩

-- In a finite directed graph with a chosen successor at each vertex, some nonempty
-- subset is permuted by the successor. Outside it we keep the identity permutation.
private lemma rotate {I : Type*} [Finite I] [Nonempty I] (next : I → I) :
    ∃ (C : Finset I) (σ : Equiv.Perm I), C.Nonempty ∧
      (∀ i ∈ C, σ i = next i) ∧ ∀ i ∉ C, σ i = i := by
  classical
  let _ := Fintype.ofFinite I
  let pool := univ.filter fun C : Finset I => C.Nonempty ∧ ∀ i ∈ C, next i ∈ C
  have start : univ ∈ pool := mem_filter.mpr ⟨mem_univ _, univ_nonempty, fun _ _ => mem_univ _⟩
  obtain ⟨C, cm, best⟩ := pool.exists_min_image Finset.card ⟨_, start⟩
  obtain ⟨pop, closed⟩ := (mem_filter.mp cm).2
  have sub : C.image next ⊆ C := by
    rintro _ m; obtain ⟨i, h, rfl⟩ := mem_image.mp m; exact closed _ h
  have im : C.image next ∈ pool := mem_filter.mpr ⟨mem_univ _, pop.image _,
    fun i m => mem_image_of_mem _ (sub m)⟩
  have full := eq_of_subset_of_card_le sub (best _ im)
  let g (i) := if i ∈ C then next i else i
  have onto : Surjective g := by
    intro y; by_cases m : y ∈ C
    · obtain ⟨x, h, e⟩ := mem_image.mp (full ▸ m); exact ⟨x, by simpa [g, h] using e⟩
    · exact ⟨y, by simp [g, m]⟩
  exact ⟨C, Equiv.ofBijective g ⟨(Finite.injective_iff_surjective).mpr onto, onto⟩, pop,
    fun i m => ite_eq_left m, fun i m => ite_eq_right m⟩

omit [DecidableEq V] in
private lemma disjoint_glue {I : Type*} {C : I → Finset V} {g : I → V → V}
    (sep : ∀ i j, i ≠ j → Disjoint (C i) (C j)) (parts : ∀ i, Valid G (C i) (g i))
    [Fintype V] (f : V → V) (h : Valid G univ f) (rest : ∀ x, (∀ i, x ∉ C i) → ∀ i, f x ∉ C i) :
    ∃ k, Valid G univ k ∧ ∀ i x, x ∈ C i → k x = g i x := by
  classical
  let k (x : V) := if m : ∃ i, x ∈ C i then g m.choose x else f x
  have inside i x (xm : x ∈ C i) : k x = g i x := by
    have m : ∃ j, x ∈ C j := ⟨i, xm⟩; have eq : m.choose = i := by
      by_contra ne; exact Finset.disjoint_left.mp (sep _ _ ne) m.choose_spec xm
    simp only [k, dite_eq_left m]; rw [eq]
  refine ⟨k, ?_, inside⟩; intro x _; refine ⟨mem_univ _, ?_⟩
  by_cases m : ∃ i, x ∈ C i
  · obtain ⟨i, m⟩ := m; have a := parts i x m; rw [inside i x m, inside i _ a.1]; exact a.2
  · have no : ¬∃ i, f x ∈ C i := by rintro ⟨i, n⟩; exact rest x (not_exists.mp m) i n
    simp only [k, dite_eq_right m, dite_eq_right no]; exact (h x (mem_univ _)).2

private lemma add_pair {A : Finset V} {a s : V} (m : a ∈ A) (out : s ∉ A) (edge : G.Adj a s)
    {g : V → V} (h : Valid G (A.erase a) g) : ∃ k, Valid G (insert s A) k ∧ k a = s := by
  classical
  let k (v : V) := if v = a then s else if v = s then a else g v
  have ne : a ≠ s := fun e => out (e ▸ m)
  have ka : k a = s := by simp [k]
  have ks : k s = a := by simp [k, ne.symm]
  refine ⟨k, ?_, ka⟩; intro x xm; by_cases xa : x = a
  · subst x; rw [ka, ks]; exact ⟨mem_insert_self .., edge, rfl⟩
  by_cases xs : x = s
  · subst x; rw [ks, ka]; exact ⟨mem_insert_of_mem m, edge.symm, rfl⟩
  obtain ⟨im, e, inv⟩ := h x (mem_erase.mpr ⟨xa, (mem_insert.mp xm).resolve_left xs⟩)
  have ns : g x ≠ s := fun eq => out (eq ▸ mem_of_mem_erase im)
  simp only [k, ite_eq_right xa, ite_eq_right xs, ite_eq_right (mem_erase.mp im).1, ite_eq_right ns]
  exact ⟨mem_insert_of_mem (mem_of_mem_erase im), e, inv⟩

-- Given a bijection from islands to separator vertices and one attaching edge for
-- each island, expose its chosen endpoint, join the pair, and keep the remainder.
private lemma realize [Fintype V] {S : Finset V} {F : Finset (Finset V)} (P : Packing G univ S F)
    (crit : ∀ A ∈ F, ∀ v ∈ A, ∃ g, Valid G (A.erase v) g) {f : V → V} (h : Valid G univ f)
    (old : F ≃ S) (old_anchor : ∀ i : F, f (old i).val ∈ i.val)
    (e : F ≃ S) (v : F → V) (here : ∀ i, v i ∈ i.val) (link : ∀ i, G.Adj (v i) (e i).val) :
    ∃ k, Valid G univ k ∧ ∀ i, k (v i) = (e i).val := by
  classical
  let C (i : F) := insert (e i).val i.val
  have sep (i j : F) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    apply Finset.disjoint_left.mpr; intro x m n
    rcases mem_insert.mp m with eq | m <;> rcases mem_insert.mp n with eq'|n
    · exact ne (e.injective (Subtype.ext (eq.symm.trans eq')))
    · exact Finset.disjoint_left.mp (P.avoid _ j.prop) n (eq ▸ (e i).prop)
    · exact Finset.disjoint_left.mp (P.avoid _ i.prop) m (eq' ▸ (e j).prop)
    · exact Finset.disjoint_left.mp (P.dis _ i.prop _ j.prop (fun eq => ne (Subtype.ext eq))) m n
  have make (i : F) : ∃ k, Valid G (C i) k ∧ k (v i) = (e i).val := by
    obtain ⟨g, hg⟩ := crit _ i.prop _ (here i)
    have out := fun m => Finset.disjoint_left.mp (P.avoid _ i.prop) m (e i).prop
    exact add_pair G (here i) out (link i) hg
  choose g ok val using make
  have rest (x : V) (no : ∀ i, x ∉ C i) (i : F) : f x ∉ C i := by
    have xs : x ∉ S := by
      intro m; have t := e.apply_symm_apply ⟨x, m⟩
      exact no _ (mem_insert.mpr (Or.inl (congrArg Subtype.val t).symm))
    intro m; rcases mem_insert.mp m with eq | im
    · let j := old.symm (e i)
      have eq' : f x = (old j).val :=
        eq.trans (congrArg Subtype.val (old.apply_symm_apply (e i))).symm
      have inside := old_anchor j; rw [← eq', (h x (mem_univ _)).2.2] at inside
      exact no j (mem_insert_of_mem inside)
    · exact no i (mem_insert_of_mem (P.closed _ i.prop _ im _ (mem_univ _) xs
        (h _ (mem_univ _)).2.1.symm))
  obtain ⟨k, hk, agree⟩ := disjoint_glue G sep ok f h rest
  exact ⟨k, hk, fun i => (agree i _ (mem_insert_of_mem (here i))).trans (val i)⟩

omit [DecidableEq V] in
private lemma unique_cut [Fintype V] [Nonempty V] {f : V → V} (h : Valid G univ f)
    (rig : Rigid G univ f) :
    ∃ (A : Finset V) (u : V), u ∈ A ∧ f u ∉ A ∧ ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = u ∧ y = f u := by
  classical
  obtain ⟨S, F, pop, P, le, crit⟩ := maximal_islands G h
  choose a mem exit using fun i : F => exit G P h i.prop
  let t (i : F) : S := ⟨f (a i), exit i⟩
  have inj : Injective t := by
    intro i j eq; have aeq : a i = a j := by
      have e := congrArg f (congrArg Subtype.val eq); change f (f (a i)) = f (f (a j)) at e
      simpa only [(h _ (mem_univ _)).2.2] using e
    by_contra ne; have dis := P.dis _ i.prop _ j.prop (fun e => ne (Subtype.ext e))
    exact Finset.disjoint_left.mp dis (mem i) (aeq ▸ mem j)
  have card : F.card = S.card := le_antisymm (by simpa using Fintype.card_le_of_injective t inj) le
  have onto := ((Fintype.bijective_iff_injective_and_card t).mpr ⟨inj, by simpa using card⟩).2
  let e := Equiv.ofBijective t ⟨inj, onto⟩
  have old (i : F) : f (e i).val ∈ i.val := by
    change f (f (a i)) ∈ _; rw [(h _ (mem_univ _)).2.2]; exact mem i
  have force (i : F) (x : V) (xm : x ∈ i.val) (s : S) (eq : f x = s.val) :
      x = a i ∧ s.val = f (a i) := by
    let j := e.symm s
    have eq' : f x = f (a j) := eq.trans (congrArg Subtype.val (e.apply_symm_apply s)).symm
    have xv : x = a j := by have k := congrArg f eq'; simpa only [(h _ (mem_univ _)).2.2] using k
    have ij : i = j := by
      by_contra ne; have dis := P.dis _ i.prop _ j.prop (fun t => ne (Subtype.ext t))
      exact Finset.disjoint_left.mp dis xm (xv ▸ mem j)
    exact ⟨ij ▸ xv, by rw [← eq, xv, ij]⟩
  by_contra! no
  have alt (i : F) : ∃ (x : V) (s : S), x ∈ i.val ∧ G.Adj x s.val ∧
      ¬(x = a i ∧ s.val = f (a i)) := by
    have outside : f (a i) ∉ i.val := fun m => Finset.disjoint_left.mp (P.avoid _ i.prop) m (exit i)
    obtain ⟨x, xm, y, ym, adj, bad⟩ := no i.val (a i) (mem i) outside
    have ys : y ∈ S := by by_contra ns; exact ym (P.closed _ i.prop _ xm _ (mem_univ _) ns adj)
    exact ⟨x, ⟨y, ys⟩, xm, adj, fun ⟨h, t⟩ => bad h t⟩
  choose v s m links bad using alt
  have _ : Nonempty ↥F := by obtain ⟨z, zm⟩ := pop; exact ⟨e.symm ⟨z, zm⟩⟩
  obtain ⟨C, σ, non, used, idle⟩ := rotate (fun i : F => e.symm (s i))
  let b (i : F) := if i ∈ C then v i else a i
  have inside (i : F) : b i ∈ i.val := by by_cases k : i ∈ C <;> simp [b, k, m, mem]
  have edge (i) : G.Adj (b i) (e (σ i)).val := by
    by_cases k : i ∈ C
    · rw [used i k, e.apply_symm_apply]; simpa [b, k] using links i
    · rw [idle i k, show b i = a i by simp [b, k]]; exact (h (a i) (mem_univ _)).2.1
  obtain ⟨g, ok, atB⟩ := realize G P crit h e old (σ.trans e) b inside edge
  obtain ⟨i, ic⟩ := non; have forced := (rig g ok (b i) (mem_univ _)).symm.trans (atB i)
  change f (b i) = (e (σ i)).val at forced
  rw [show b i = v i from ite_eq_left ic, used i ic, e.apply_symm_apply] at forced
  exact bad i (force i (v i) (m i) (s i) forced)

omit [DecidableEq V] in
private lemma valid_full [Fintype V] {M : G.Subgraph} (h : M.IsPerfectMatching) :
    Valid G univ (partner G h) :=
  fun x _ => ⟨mem_univ _, M.adj_sub (partner_adj G h x), partner_inv G h x⟩
omit [DecidableEq V] in
private lemma rigid_full [Fintype V] {M : G.Subgraph} (h : M.IsPerfectMatching)
    (uniq : ∀ N : G.Subgraph, N.IsPerfectMatching → N = M) : Rigid G univ (partner G h) := by
  intro g hg x _; have e := uniq _ (sub_perfect G g (fun z => (hg z (mem_univ _)).2.1)
    (fun z => (hg z (mem_univ _)).2.2))
  have adj : M.Adj x (g x) := e ▸ (show (subgraph G g _ _).Adj x (g x) from rfl)
  exact (Subgraph.isPerfectMatching_iff.mp h x).unique adj (partner_adj ..)

omit [DecidableEq V] in
private lemma cut_bridge {A : Finset V} {u v : V} (um : u ∈ A) (vm : v ∉ A)
    (cross : ∀ x ∈ A, ∀ y ∉ A, G.Adj x y → x = u ∧ y = v) : G.IsBridge s(u, v) := by
  rintro ⟨p⟩; obtain ⟨d, _, m, n⟩ := p.exists_boundary_dart (A : Set V) um vm
  obtain ⟨edge, no⟩ := deleteEdges_adj.mp d.adj; obtain ⟨a, b⟩ := cross _ m _ n edge
  exact no (Set.mem_singleton_iff.mpr (congrArg₂ Sym2.mk a b))

omit [DecidableEq V] in
/-- **Kotzig's matching-bridge theorem.** In a nonempty finite graph with a unique
perfect matching, an edge *of that matching* is a bridge of the original graph. The
graph need not be bipartite, and connectedness is not needed. The nonempty hypothesis
is essential: the empty graph has a unique perfect matching but no edges.

Source: Anton Kotzig, *Z teórie konečných grafov s lineárnym faktorom. II* (1959) (not read; unverified); Lê Thành Dũng Nguyễn, [*Unique perfect matchings, forbidden transitions and proof nets for linear logic with Mix*, Theorem 2.3, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6). -/
public theorem exists_matching_bridge [Finite V] [Nonempty V] {M : G.Subgraph}
    (hm : M.IsPerfectMatching)
    (unique : ∀ N : G.Subgraph, N.IsPerfectMatching → N = M) :
    ∃ u v, M.Adj u v ∧ G.IsBridge s(u, v) := by
  classical let _ := Fintype.ofFinite V
  obtain ⟨A, u, um, vm, sep⟩ := unique_cut G (valid_full G hm) (rigid_full G hm unique)
  exact ⟨u, partner G hm u, partner_adj .., cut_bridge G um vm sep⟩

/-- **A forced-edge cut on an active graph.** The odd vertex set lies inside the
active set and has exactly one crossing edge there, with inside endpoint `u` and outside
endpoint `v`. Edges to already removed vertices do not count in this test.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); this odd-cut certificate describes a matching bridge locally. -/
@[expose] public def OddCut (s A : Finset V) (u v : V) :=
  A ⊆ s ∧ u ∈ A ∧ v ∈ s ∧ v ∉ A ∧ G.Adj u v ∧ Odd A.card ∧
    ∀ x ∈ A, ∀ y ∈ s, y ∉ A → G.Adj x y → x = u ∧ y = v

omit [DecidableEq V] in
private lemma forced {s A : Finset V} {u v} (c : OddCut G s A u v)
    {f} (h : Valid G s f) : f u = v := by
  obtain ⟨sub, _, _, _, _, odd, cross⟩ := c
  by_contra ne; apply Nat.not_even_iff_odd.mpr odd; apply valid_even G A f
  intro x m; have ok := h x (sub m); refine ⟨?_, ok.2⟩; by_contra out
  obtain ⟨rfl, eq⟩ := cross x m _ ok.1 out ok.2.1; exact ne eq

/-- **Remove a matched pair.** Only the two endpoints disappear from the active set;
all subsequent adjacency and cut checks use the remaining induced graph.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), the inverse of the matched-pair addition. -/
@[expose] public def rest (s : Finset V) (u v : V) := (s.erase u).erase v
private lemma in_rest {s : Finset V} {u v x : V} :
    x ∈ rest s u v ↔ x ≠ v ∧ x ≠ u ∧ x ∈ s := by simp [rest]
private lemma restrict {s A : Finset V} {u v} (c : OddCut G s A u v)
    {f} (h : Valid G s f) : Valid G (rest s u v) f := by
  intro x m; obtain ⟨xv, xu, xs⟩ := in_rest.mp m; obtain ⟨im, adj, inv⟩ := h x xs
  have fu := forced G c h; have us := c.1 c.2.1
  have fv : f v = u := by rw [← fu]; exact (h u us).2.2
  refine ⟨in_rest.mpr ⟨?_, ?_, im⟩, adj, inv⟩
  · intro eq; rw [eq, fv] at inv; exact xu inv.symm
  · intro eq; rw [eq, fu] at inv; exact xv inv.symm
private lemma extend {s A : Finset V} {u v} (c : OddCut G s A u v)
    {g} (h : Valid G (rest s u v) g) :
    ∃ f, Valid G s f ∧ ∀ x ∈ rest s u v, f x = g x := by
  have ne := c.2.2.2.2.1.ne
  let f (x : V) := if x = u then v else if x = v then u else g x
  have fu : f u = v := by simp [f]
  have fv : f v = u := by simp [f, ne.symm]
  have keep (x : V) (m : x ∈ rest s u v) : f x = g x := by
    simp [f, (in_rest.mp m).1, (in_rest.mp m).2.1]
  refine ⟨f, ?_, keep⟩; intro x xs; by_cases ux : x = u
  · subst x; rw [fu, fv]; exact ⟨c.2.2.1, c.2.2.2.2.1, rfl⟩
  by_cases vx : x = v
  · subst x; rw [fv, fu]; exact ⟨c.1 c.2.1, c.2.2.2.2.1.symm, rfl⟩
  have m := in_rest.mpr ⟨vx, ux, xs⟩; obtain ⟨im, e, inv⟩ := h _ m
  rw [keep _ m, keep _ im]; exact ⟨(in_rest.mp im).2.2, e, inv⟩

private def UniqueOn (s : Finset V) := ∃ f, Valid G s f ∧ Rigid G s f
private lemma peel_iff {s A : Finset V} {u v} (c : OddCut G s A u v) :
    UniqueOn G s ↔ UniqueOn G (rest s u v) := by
  constructor
  · rintro ⟨f, h, rig⟩; refine ⟨f, restrict G c h, ?_⟩; intro g hg x m
    obtain ⟨k, hk, keep⟩ := extend G c hg
    exact (keep x m).symm.trans (rig k hk x (in_rest.mp m).2.2)
  · rintro ⟨k, hk, rig⟩; obtain ⟨f, h, keep⟩ := extend G c hk; refine ⟨f, h, ?_⟩
    intro g hg x m; by_cases xu : x = u; · subst x; rw [forced G c hg, forced G c h]
    by_cases xv : x = v
    · subst x; have fu := forced G c h; have gu := forced G c hg; have us := c.1 c.2.1
      exact (gu ▸ (hg u us).2.2).trans (fu ▸ (h u us).2.2).symm
    · have xm := in_rest.mpr ⟨xv, xu, m⟩
      exact (rig g (restrict G c hg) x xm).trans (keep _ xm).symm

omit [DecidableEq V] in
private lemma unique_iff_graph [Fintype V] :
    UniqueOn G univ ↔ ∃! M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨f, h, rig⟩; let adj := fun x => (h x (mem_univ _)).2.1
    let inv := fun x => (h x (mem_univ _)).2.2
    refine ⟨_, sub_perfect G f adj inv, ?_⟩; intro N pm
    have eq := funext fun x => rig _ (valid_full G pm) x (mem_univ _)
    rw [← graph_partner G pm]; congr
  · rintro ⟨M, h, uniq⟩; exact ⟨partner G h, valid_full G h, rigid_full G h uniq⟩

omit [DecidableEq V] in
private lemma cut_on {s : Finset V} (pop : s.Nonempty) (uniq : UniqueOn G s) :
    ∃ A u v, OddCut G s A u v := by
  classical
  let H := G.induce (s : Set V); have _ : Nonempty ↥s := ⟨⟨pop.choose, pop.choose_spec⟩⟩
  obtain ⟨f, h, rig⟩ := uniq; let F (x : s) : s := ⟨f x.val, (h _ x.prop).1⟩
  have pair : Valid H univ F :=
    fun x _ => ⟨mem_univ _, (h _ x.prop).2.1, Subtype.ext (h _ x.prop).2.2⟩
  have strict : Rigid H univ F := by
    intro g hg x _; let k (v : V) := if m : v ∈ s then (g ⟨v, m⟩).val else v
    have ku (x : s) : k x.val = (g x).val := by simp [k, x.prop]
    have ok : Valid G s k := by
      intro v m; rw [ku ⟨v, m⟩, ku (g ⟨v, m⟩)]; have d := hg ⟨v, m⟩ (mem_univ _)
      exact ⟨(g _).prop, d.2.1, congrArg Subtype.val d.2.2⟩
    apply Subtype.ext; exact (ku x).symm.trans (rig k ok _ x.prop)
  obtain ⟨B, u, um, out, cross⟩ := unique_cut H pair strict
  let A := B.image Subtype.val; have am (x : s) : x.val ∈ A ↔ x ∈ B := by simp [A]
  have sub : A ⊆ s := by intro y ym; obtain ⟨x, _, rfl⟩ := mem_image.mp ym; exact x.prop
  have uA := (am u).mpr um; have notA : f u.val ∉ A := fun m => out ((am (F u)).mp m)
  have ext (x) (xm : x ∈ A) (y) (ys : y ∈ s) (ym : y ∉ A)
      (e : G.Adj x y) : x = u.val ∧ y = f u.val := by
    obtain ⟨a, b⟩ := cross ⟨x, sub xm⟩ ((am _).mp xm) ⟨y, ys⟩ (fun m => ym ((am _).mpr m)) e
    exact ⟨congrArg Subtype.val a, congrArg Subtype.val b⟩
  refine ⟨A, u.val, f u.val, sub, uA, (h _ u.prop).1, notA, (h _ u.prop).2.1, ?_, ext⟩
  have even : Even (A.erase u.val).card := by
    apply valid_even G _ f; intro x m; obtain ⟨ne, xm⟩ := mem_erase.mp m; have ok := h x (sub xm)
    refine ⟨mem_erase.mpr ⟨?_, ?_⟩, ok.2⟩
    · intro eq; have y := ok.2.2; rw [eq] at y; exact notA (y ▸ xm)
    · by_contra no; exact ne (ext x xm (f x) ok.1 no ok.2.1).1
  obtain ⟨k, eq⟩ := even; exact ⟨k, by have := card_erase_add_one uA; omega⟩

/-- **Check one forced-edge witness.** The two endpoints and the odd side of the
cut are checked against the graph induced by the active vertices, not just against the
original graph or an asserted list of bridges.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the finite certificate verifier is derived here. -/
@[expose] public def cutCheck [Fintype V] [DecidableRel G.Adj] (s : Finset V)
    (d : V × V × Finset V) : Bool :=
  @decide (OddCut G s d.2.2 d.1 d.2.1) (by unfold OddCut; infer_instance)

/-- **Verify successive matching bridges.** A step consists of its inside endpoint,
its outside endpoint and the odd side witnessing a unique crossing edge. Both endpoints
are then removed. A certificate must exhaust all vertices; the empty graph takes the
empty certificate.

Source: Nguyễn, [§2.2, Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the sequential odd-cut verifier is derived here. -/
@[expose] public def accepts [Fintype V] [DecidableRel G.Adj] (s : Finset V) :
    List (V × V × Finset V) → Bool
  | [] => decide (s = ∅)
  | d :: ds => cutCheck G s d && accepts (rest s d.1 d.2.1) ds

private lemma check_cut [Fintype V] [DecidableRel G.Adj] {s : Finset V} {d : V × V × Finset V} :
    cutCheck G s d = true ↔ OddCut G s d.2.2 d.1 d.2.1 := by simp [cutCheck]
omit [DecidableEq V] in
private lemma empty_unique : UniqueOn G ∅ := ⟨id, by simp [Valid], by simp [Rigid]⟩
private lemma accept_unique [Fintype V] [DecidableRel G.Adj] (s : Finset V) (ds)
    (ok : accepts G s ds = true) : UniqueOn G s := by
  induction ds generalizing s with
  | nil =>
    have eq : s = ∅ := by simpa [accepts] using ok
    exact eq ▸ empty_unique G
  | cons d ds ih =>
    rw [accepts, Bool.and_eq_true, check_cut] at ok; exact (peel_iff G ok.1).mpr (ih _ ok.2)
private lemma short {s A : Finset V} {u v} (c : OddCut G s A u v) :
    (rest s u v).card + 2 = s.card := by
  have one := card_erase_add_one (c.1 c.2.1)
  have two := card_erase_add_one (mem_erase.mpr ⟨c.2.2.2.2.1.ne.symm, c.2.2.1⟩ : v ∈ s.erase u)
  unfold rest; omega

/-- **Enumerate candidate cut certificates.** Both endpoints come from the vertex
list. Taking sublists enumerates every possible inside vertex set when the list is
complete; invalid triples are discarded by the verifier.

Source: Nguyễn, [§2.2, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the certificate enumeration is derived here. -/
@[expose] public def candidates (order : List V) := order.flatMap fun u => order.flatMap fun v =>
  order.sublists.map fun l => (u, v, l.toFinset)
private lemma available (order : List V) (covers : ∀ x, x ∈ order)
    (d : V × V × Finset V) : d ∈ candidates order := by
  obtain ⟨u, v, A⟩ := d; let l := order.filter fun x => decide (x ∈ A)
  have eq : l.toFinset = A := by ext x; simp [l, covers]
  exact List.mem_flatMap.mpr ⟨u, covers _, List.mem_flatMap.mpr ⟨v, covers _, List.mem_map.mpr
    ⟨l, List.mem_sublists.mpr (List.filter_sublist ..), by rw [eq]⟩⟩⟩

/-- **Peel from a supplied pool of witnesses.** Take the first triple that passes
on the current active set. Exhausting the depth or finding no witness on a nonempty
set returns failure. This entry point also permits a caller to supply a smaller pool.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the bounded search is derived here. -/
@[expose] public def search [Fintype V] [DecidableRel G.Adj] (pool : List (V × V × Finset V)) :
    ℕ → Finset V → Option (List (V × V × Finset V))
  | 0, s => if s = ∅ then some [] else none
  | n + 1, s => if s = ∅ then some [] else do
      let d ← pool.find? (cutCheck G s)
      let ds ← search pool n (rest s d.1 d.2.1)
      return d :: ds
private lemma search_sound [Fintype V] [DecidableRel G.Adj] (pool) (n : ℕ) (s : Finset V)
    {ds} (ok : search G pool n s = some ds) :
    accepts G s ds = true := by
  induction n generalizing s ds with
  | zero => simp only [search] at ok; split at ok <;> simp_all [accepts]
  | succ n ih =>
    rw [search] at ok; split at ok
    · simp_all [accepts]
    · cases found : pool.find? (cutCheck G s) with
      | none => simp [found] at ok
      | some d =>
        cases tail : search G pool n (rest s d.1 d.2.1) with
        | none => simp [found, tail] at ok
        | some xs =>
          have eq : d :: xs = ds := by simpa [found, tail] using ok
          subst ds; rw [accepts, Bool.and_eq_true]; exact ⟨List.find?_some found, ih _ tail⟩
private lemma search_complete [Fintype V] [DecidableRel G.Adj] (pool)
    (covers : ∀ d, d ∈ pool) (n : ℕ) (s : Finset V)
    (le : s.card ≤ n) (uq : UniqueOn G s) : ∃ ds, search G pool n s = some ds := by
  induction n generalizing s with
  | zero => have eq := card_eq_zero.mp (by omega : s.card = 0); simp [search, eq]
  | succ n ih =>
    rw [search]; split_ifs with empty; · exact ⟨[], rfl⟩
    obtain ⟨A, u, v, good⟩ := cut_on G (nonempty_iff_ne_empty.mpr empty) uq
    cases eq : pool.find? (cutCheck G s) with
    | none => exact ((List.find?_eq_none.mp eq) _ (covers (u, v, A)) ((check_cut G).mpr good)).elim
    | some d =>
      have cut := (check_cut G).mp (List.find?_some eq); have m := short G cut
      obtain ⟨ds, e⟩ := ih _ (by omega) ((peel_iff G cut).mp uq); exact ⟨d :: ds, by simp [e]⟩

/-- **Construct a certificate or reject.** Scan candidate cuts generated from a vertex
list, take the first forced edge available, and repeat. A list containing every vertex
is sufficient; duplicates do not affect correctness. The exhaustive subset search makes
no claim to the complexity of specialized bridge-finding algorithms.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the greedy witness search and its correctness are derived here. -/
@[expose] public def solve [Fintype V] [DecidableRel G.Adj] (order : List V) :=
  search G (candidates order) (Fintype.card V) univ

/-- **Every returned certificate passes.** Soundness does not assume a complete
vertex list: even with an incomplete search space no false certificate is returned.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); correctness of the search is derived here. -/
public theorem solve_sound [Fintype V] [DecidableRel G.Adj] (order : List V)
    {ds} (ok : solve G order = some ds) :
    accepts G univ ds = true := search_sound G _ _ _ ok

/-- **Exact recognition of a unique perfect matching.** With all vertices available,
the procedure returns a certificate if and only if there exists exactly one perfect
matching in the library's subgraph sense. An arbitrary choice among valid odd-cut
witnesses is safe because every perfect matching uses the crossing edge.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); completeness of the decision procedure is derived here. -/
public theorem solve_iff [Fintype V] [DecidableRel G.Adj] (order : List V)
    (covers : ∀ x, x ∈ order) :
    (∃ ds, solve G order = some ds) ↔ ∃! M : G.Subgraph, M.IsPerfectMatching := by
  rw [← unique_iff_graph]; exact ⟨fun ⟨ds, h⟩ => accept_unique G _ ds (solve_sound G order h),
    fun uq => search_complete G _ (available order covers) _ _ (le_of_eq card_univ) uq⟩

/-- **Certificate characterization without a prescribed search order.** There is a
sequence of verified matching-bridge deletions exhausting the graph if and only if it
has a unique perfect matching. No connectivity assumption is needed on the remainders.

Source: Nguyễn, [§2.2, Theorem 2.4 and Remark 2.5, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); in the deletion direction this is the odd-cut formulation. -/
public theorem accepts_iff [Fintype V] [DecidableRel G.Adj] :
    (∃ ds, accepts G univ ds = true) ↔ ∃! M : G.Subgraph, M.IsPerfectMatching := by
  constructor
  · rintro ⟨ds, h⟩; exact (unique_iff_graph G).mp (accept_unique G _ ds h)
  · intro uq; classical
    let order := (univ : Finset V).toList
    obtain ⟨ds, ok⟩ := (solve_iff G order (by simp [order])).mpr uq
    exact ⟨ds, solve_sound G order ok⟩

private lemma replay [Fintype V] [DecidableRel G.Adj] (s : Finset V) (ds)
    (valid : accepts G s ds = true) {f} (h : Valid G s f) :
    (∀ d ∈ ds, d.1 ∈ s ∧ f d.1 = d.2.1) ∧
      (∀ x ∈ s, ∃ d ∈ ds, (x = d.1 ∧ f x = d.2.1) ∨ (x = d.2.1 ∧ f x = d.1)) ∧
        ds.length * 2 = s.card := by
  induction ds generalizing s with
  | nil =>
    have eq : s = ∅ := by simpa [accepts] using valid
    simp [eq]
  | cons d ds ih =>
    rw [accepts, Bool.and_eq_true, check_cut] at valid; obtain ⟨c, t⟩ := valid
    obtain ⟨sound, all, len⟩ := ih _ t (restrict G c h)
    have eq := forced G c h; have us := c.1 c.2.1; have back : f d.2.1 = d.1 := eq ▸ (h _ us).2.2
    refine ⟨?_, ?_, by have := short G c; simp only [List.length_cons]; omega⟩
    · intro p m; rcases List.mem_cons.mp m with rfl | m; · exact ⟨us, eq⟩
      exact ⟨(in_rest.mp (sound _ m).1).2.2, (sound _ m).2⟩
    · intro x xm; by_cases xu : x = d.1; · subst x; exact ⟨d, by simp, Or.inl ⟨rfl, eq⟩⟩
      by_cases xv : x = d.2.1; · subst x; exact ⟨d, by simp, Or.inr ⟨rfl, back⟩⟩
      obtain ⟨p, m, k⟩ := all _ (in_rest.mpr ⟨xv, xu, xm⟩); exact ⟨p, List.mem_cons_of_mem _ m, k⟩

/-- **Recover the actual perfect matching from the certificate.** In any perfect
matching of the graph, its matched edges are exactly the endpoint pairs recorded in
an accepted certificate, up to reversal. There are exactly half as many steps as
vertices. In particular the search constructs the matching, not just a yes/no answer.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the replay statement follows the certificate step by step. -/
public theorem matching_of_certificate [Fintype V] [DecidableRel G.Adj] {ds}
    (ok : accepts G univ ds = true)
    {M : G.Subgraph} (pm : M.IsPerfectMatching) : ds.length * 2 = Fintype.card V ∧ ∀ x y,
    M.Adj x y ↔ ∃ d ∈ ds, (x = d.1 ∧ y = d.2.1) ∨ (x = d.2.1 ∧ y = d.1) := by
  obtain ⟨sound, all, len⟩ := replay G univ ds ok (valid_full G pm)
  refine ⟨by simpa using len, ?_⟩; intro x y; constructor
  · intro edge; have eq := (Subgraph.isPerfectMatching_iff.mp pm x).unique (partner_adj G pm x) edge
    obtain ⟨d, m, h⟩ := all x (mem_univ _); exact ⟨d, m, eq ▸ h⟩
  · rintro ⟨d, m, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact (sound d m).2 ▸ partner_adj G pm d.1
    · exact ((sound d m).2 ▸ partner_adj G pm d.1).symm

omit [DecidableEq V] in
/-- **A second perfect matching when no matched edge is a bridge.** For a given
perfect matching in a nonempty finite graph it suffices to test its own edges, not
every edge of the host. If all of them fail the bridge test, another perfect matching
exists.

Source: Nguyễn, [§2.2, Theorem 2.3, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6), by contraposition. -/
public theorem alternative [Finite V] [Nonempty V] {M : G.Subgraph} (pm : M.IsPerfectMatching)
    (no : ∀ x y, M.Adj x y → ¬G.IsBridge s(x, y)) :
    ∃ N : G.Subgraph, N.IsPerfectMatching ∧ N ≠ M := by
  by_contra! h; obtain ⟨x, y, e, b⟩ := exists_matching_bridge G pm h; exact no x y e b

omit [DecidableEq V] in
/-- **Every accepted cut is a bridge in the current induced graph.** Its two
endpoints are kept as vertices of the active graph. Paths leaving the proposed odd
side must traverse their edge, so deleting it disconnects these endpoints.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); this is the cut criterion underlying certificate replay. -/
public theorem OddCut.isBridge {s A : Finset V} {u v : V} (c : OddCut G s A u v) :
    (G.induce (s : Set V)).IsBridge s((⟨u, c.1 c.2.1⟩ : s), (⟨v, c.2.2.1⟩ : s)) := by
  classical
  let B := (univ : Finset s).filter fun x => x.val ∈ A
  apply cut_bridge (G.induce (s : Set V)) (A := B)
  · exact mem_filter.mpr ⟨mem_univ _, c.2.1⟩
  · exact fun m => c.2.2.2.1 (mem_filter.mp m).2
  · intro x xm y ym edge
    have no : y.val ∉ A := fun m => ym (mem_filter.mpr ⟨mem_univ _, m⟩)
    obtain ⟨a, b⟩ := c.2.2.2.2.2.2 x.val (mem_filter.mp xm).2 y.val y.prop no edge
    exact ⟨Subtype.ext a, Subtype.ext b⟩

omit [DecidableEq V] in
/-- **A bridge used by a perfect matching has an odd-cut witness.** One may use
as its inside set the vertices reachable from its first endpoint after edge deletion.
Deleting that endpoint leaves its side perfectly paired. This explains why checking
odd cardinality rejects bridges which are not used by any perfect matching.

Source: Nguyễn, [§2.2, Theorems 2.3–2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); the explicit odd-side witness is derived here. -/
public theorem oddCut_of_matching_bridge [Fintype V] {M : G.Subgraph} (pm : M.IsPerfectMatching)
    {u v : V} (uv : M.Adj u v) (bridge : G.IsBridge s(u, v)) : ∃ A, OddCut G univ A u v := by
  classical
  let H := G.deleteEdges {s(u, v)}; let A := univ.filter (H.Reachable u)
  have mem (x) : x ∈ A ↔ H.Reachable u x := by simp [A]
  have inside : u ∈ A := (mem u).mpr (.refl _); have out : v ∉ A := fun m => bridge ((mem v).mp m)
  have cross (x) (xm : x ∈ A) (y) (ym : y ∉ A) (e : G.Adj x y) : x = u ∧ y = v := by
    by_cases same : s(x, y) = s(u, v)
    · rcases Sym2.eq_iff.mp same with h | h
      · exact h
      · exact (ym (h.2 ▸ inside)).elim
    · have step : H.Adj x y := deleteEdges_adj.mpr ⟨e, fun m => same (Set.mem_singleton_iff.mp m)⟩
      exact (ym ((mem y).mpr (((mem x).mp xm).trans step.reachable))).elim
  have fu : partner G pm u = v :=
    (Subgraph.isPerfectMatching_iff.mp pm u).unique (partner_adj G pm u) uv
  have ev : Even (A.erase u).card := by
    apply valid_even G _ (partner G pm); intro x m; obtain ⟨ne, xm⟩ := mem_erase.mp m
    have adj := M.adj_sub (partner_adj G pm x); have inv := partner_inv G pm x
    refine ⟨mem_erase.mpr ⟨?_, ?_⟩, adj, inv⟩
    · intro eq; rw [eq, fu] at inv; exact out (inv ▸ xm)
    · by_contra no; exact ne (cross x xm _ no adj).1
  obtain ⟨k, hk⟩ := ev; have count := card_erase_add_one inside
  exact ⟨A, subset_univ _, inside, mem_univ _, out, M.adj_sub uv, ⟨k, by omega⟩,
    fun x m y _ => cross x m y⟩

omit [DecidableEq V] in
/-- **All perfect matchings agree on matched bridges.** If one perfect matching
uses a particular bridge, every perfect matching uses it. This does not assert that
every bridge in a graph with a perfect matching is matched.

Source: Nguyễn, [§2.2, Theorem 2.4, p. 27:6](https://arxiv.org/pdf/1901.10247v5#page=6); this follows from parity on the separated side. -/
public theorem matched_bridge_forced [Finite V] {M N : G.Subgraph} (pm : M.IsPerfectMatching)
    (pn : N.IsPerfectMatching) {u v : V} (uv : M.Adj u v) (b : G.IsBridge s(u, v)) : N.Adj u v := by
  classical let _ := Fintype.ofFinite V
  obtain ⟨A, c⟩ := oddCut_of_matching_bridge G pm uv b
  exact forced G c (valid_full G pn) ▸ partner_adj G pn u

end SimpleGraph.MatchingBridge

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.LineGraph
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

/-!
# Whitney's line-graph isomorphism theorem

Recover connected simple roots **up to isomorphism**. This is not an assertion that
every prescribed edge permutation lifts at small orders. `line_iso_iff` states the root
classification. `prescribed_iff` gives the separate two-sided star criterion for a chosen
edge isomorphism, and `unique_lift_of_large` applies it when one root has at least five vertices.
-/
namespace SimpleGraph.WhitneyRoot
open Function Finset
variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

private def touch {A : Type*} (a b : Sym2 A) := ∃ x, x ∈ a ∧ x ∈ b
private lemma meet_mk {A : Type*} (a b c d : A) :
    touch s(a, b) s(c, d) ↔ a = c ∨ a = d ∨ b = c ∨ b = d := by
  simp only [touch, Sym2.mem_iff]; aesop
private lemma meet_edge (e f : G.edgeSet) : touch e.val f.val ↔ e = f ∨ G.lineGraph.Adj e f := by
  rw [lineGraph_adj_iff_exists]; constructor
  · intro h; by_cases eq : e = f; · exact Or.inl eq
    exact Or.inr ⟨eq, h⟩
  · rintro (rfl | ⟨_, h⟩); · exact ⟨e.val.out.1, Sym2.out_fst_mem _, Sym2.out_fst_mem _⟩
    exact h
private lemma map_touch (F : G.lineGraph ≃g H.lineGraph) (e f : G.edgeSet) :
    touch (F e).val (F f).val ↔ touch e.val f.val := by
  rw [meet_edge, meet_edge, F.injective.eq_iff, F.map_rel_iff]

private lemma closed_all (conn : G.Connected) (S : Set V) (start : S.Nonempty)
    (closed : ∀ x ∈ S, ∀ y, G.Adj x y → y ∈ S) : ∀ v, v ∈ S := by
  obtain ⟨u, m⟩ := start; intro v; obtain ⟨p⟩ := conn u v; induction p with
  | nil => exact m
  | cons e p ih => exact ih (closed _ m _ e)

/-- **Star preservation in one direction.** For each root vertex, the images of its
incident edges share a vertex in the second root. The definition includes stars of
size zero or one and says nothing about a chosen image of the vertex itself.

Source: Hans Cuypers, [*Whitney's Theorem for Line Graphs of Multi-Graphs*, §1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), incidence and induced maps; the star predicate is used here. -/
@[expose] public def PreservesStars (F : G.lineGraph ≃g H.lineGraph) :=
  ∀ x : V, ∃ y : W, ∀ e : G.edgeSet, x ∈ e.val → y ∈ (F e).val

private def signature (G : SimpleGraph V) (v : V) : Set G.edgeSet := {e | v ∈ e.val}
private lemma has_edge (conn : G.Connected) [Nontrivial V] (x : V) :
    ∃ e : G.edgeSet, x ∈ e.val := by
  obtain ⟨v, ne⟩ := exists_ne x; obtain ⟨y, adj⟩ := (conn x v).nonempty_neighborSet_left ne.symm
  exact ⟨⟨s(x, y), adj⟩, Sym2.mem_mk_left ..⟩

-- Two vertices with identical incidence in a connected graph are the whole graph:
-- any neighbor of either must be the other. This explains the two-vertex exception
-- for uniqueness of the *inducing map*, though not for uniqueness of the root.
private lemma sig_inj [Fintype V] (conn : G.Connected) (big : 3 ≤ Fintype.card V) :
    Injective (signature G) := by
  classical
  intro u v eq; by_contra ne
  have same (e : G.edgeSet) : u ∈ e.val ↔ v ∈ e.val := Set.ext_iff.mp eq e
  have all := closed_all conn ({u, v} : Set V) ⟨u, by simp⟩ (by
    intro x xm y adj; rcases (show x = u ∨ x = v from xm) with xu | xm
    · subst x; have h := (same ⟨s(u, y), adj⟩).mp (Sym2.mem_mk_left ..)
      simp only [Sym2.mem_iff] at h; grind
    · have ex : x = v := xm; subst x
      have h := (same ⟨s(v, y), adj⟩).mpr (Sym2.mem_mk_left ..)
      simp only [Sym2.mem_iff] at h; grind)
  have le := Finset.card_le_card (show (univ : Finset V) ⊆ {u, v}
    from fun x _ => by simpa using all x)
  have bound := Finset.card_insert_le u ({v} : Finset V)
  simp only [card_univ, card_singleton] at *; omega

private lemma exact_star (F : G.lineGraph ≃g H.lineGraph) (fwd : PreservesStars F)
    (back : PreservesStars F.symm)
    (x : V) (non : ∃ e : G.edgeSet, x ∈ e.val) :
    ∃ y : W, ∀ e : G.edgeSet, x ∈ e.val ↔ y ∈ (F e).val := by
  classical
  obtain ⟨e, m⟩ := non; obtain ⟨y, all⟩ := fwd x; obtain ⟨v, inv⟩ := back y
  have rev (a : G.edgeSet) (ay : y ∈ (F a).val) : v ∈ a.val := by simpa using inv (F a) ay
  by_cases eq : x = v
  · subst v; exact ⟨y, fun a => ⟨all a, rev a⟩⟩
  have vm := rev e (all e m); have endpoints := (Sym2.mem_and_mem_iff eq).mp ⟨m, vm⟩
  have lone (a : G.edgeSet) (xm : x ∈ a.val) : a = e :=
    Subtype.ext (Sym2.eq_of_ne_mem eq xm (rev a (all a xm)) m vm)
  obtain ⟨b, bm⟩ := fwd v; let bb := bm e vm; let z := Sym2.Mem.other bb
  have zm : z ∈ (F e).val := Sym2.other_mem bb
  have zb : z ≠ b := H.edge_other_ne (F e).prop bb
  obtain ⟨w, wm⟩ := back z
  have wi (a : G.edgeSet) (h : z ∈ (F a).val) : w ∈ a.val := by simpa using wm (F a) h
  have where_at :=  wi e zm; rw [endpoints, Sym2.mem_iff] at where_at
  refine ⟨z, fun a => ⟨fun xm => lone a xm ▸ zm, ?_⟩⟩; intro h
  rcases where_at with rfl | rfl; · exact wi a h
  have ae : F a = F e := Subtype.ext (Sym2.eq_of_ne_mem zb h (bm a (wi a h)) zm bb)
  exact F.injective ae ▸ m

private lemma incident_adj {u v : V} (ne : u ≠ v) :
    G.Adj u v ↔ ∃ e : G.edgeSet, u ∈ e.val ∧ v ∈ e.val := by
  constructor
  · intro h; exact ⟨⟨s(u, v), h⟩, Sym2.mem_mk_left .., Sym2.mem_mk_right ..⟩
  · rintro ⟨e, h, k⟩; have eq := (Sym2.mem_and_mem_iff ne).mp ⟨h, k⟩
    change s(u, v) ∈ G.edgeSet; rw [← eq]; exact e.prop

/-- **Recover vertices from stars when incidence is preserved in both directions.** On
connected roots of order at least three, the prescribed edge map is then induced by a
vertex isomorphism. Leaves are recovered as the other endpoint of their unique edge.

Source: Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), inducing a line-graph isomorphism; the two-sided star criterion is proved here. -/
public theorem induced_of_preserves [Fintype V] [Fintype W] (g : G.Connected) (h : H.Connected)
    (gv : 3 ≤ Fintype.card V) (hv : 3 ≤ Fintype.card W) (F : G.lineGraph ≃g H.lineGraph)
    (good : PreservesStars F) (rev : PreservesStars F.symm) : ∃ f : G ≃g H, f.lineGraph = F := by
  classical
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card V)
  let _ := Fintype.one_lt_card_iff_nontrivial.mp (by omega : 1 < Fintype.card W)
  choose f fs using fun x => exact_star F good rev x (has_edge g x)
  choose t ts using fun y => exact_star F.symm rev good y (has_edge h y)
  have l (x) : t (f x) = x := by
    apply sig_inj g gv; ext e; change t (f x) ∈ e.val ↔ x ∈ e.val
    exact (by simpa using (ts (f x) (F e)).symm.trans (fs x e).symm)
  have rr (y) : f (t y) = y := by
    apply sig_inj h hv; ext e; change f (t y) ∈ e.val ↔ y ∈ e.val
    exact (by simpa using (fs (t y) (F.symm e)).symm.trans (ts y e).symm)
  let iso : G ≃g H := { toEquiv := ⟨f, t, l, rr⟩
                        map_rel_iff' := ?_ }
  case refine_1 =>
    intro x y; change H.Adj (f x) (f y) ↔ G.Adj x y; by_cases eq : x = y; · subst y; simp
    rw [incident_adj (fun e => eq ((Function.LeftInverse.injective l) e)), incident_adj eq]
    constructor
    · rintro ⟨d, m, n⟩; refine ⟨F.symm d, (fs _ _).mpr ?_, (fs _ _).mpr ?_⟩ <;> simpa
    · rintro ⟨d, m, n⟩; exact ⟨F d, (fs _ _).mp m, (fs _ _).mp n⟩
  refine ⟨iso, ?_⟩; apply RelIso.ext; intro e; apply Subtype.ext; obtain ⟨⟨a, b⟩, ab⟩ := e
  change s(f a, f b) = (F ⟨s(a, b), ab⟩).val
  have ne : f a ≠ f b := fun e => (G.mem_edgeSet.mp ab).ne ((Function.LeftInverse.injective l) e)
  exact ((Sym2.mem_and_mem_iff ne).mp
    ⟨(fs a _).mp (Sym2.mem_mk_left ..), (fs b _).mp (Sym2.mem_mk_right ..)⟩).symm

-- Three pairwise intersecting distinct two-element sets with no common point close
-- a triangle. Starting with the pair a,b, choose an edge missing a and one missing b.
private lemma obstruction (F : G.lineGraph ≃g H.lineGraph) (h : H.Connected)
    (bad : ¬PreservesStars F) :
    ∃ (x : V) (e f g : G.edgeSet) (a b c : W), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      x ∈ e.val ∧ x ∈ f.val ∧ x ∈ g.val ∧ (F e).val = s(a, b) ∧ (F f).val = s(b, c)
        ∧ (F g).val = s(c, a) := by
  classical
  unfold PreservesStars at bad; push Not at bad; obtain ⟨x, missing⟩ := bad
  obtain ⟨y⟩ := h.nonempty; obtain ⟨e, em, _⟩ := missing y
  let a := (F e).val.out.1; let b := (F e).val.out.2
  have ee : (F e).val = s(a, b) := (Sym2.mk_fst_out_snd_out _).symm
  have ab : a ≠ b := (show H.Adj a b by change s(a, b) ∈ H.edgeSet; rw [← ee]; exact (F e).prop).ne
  obtain ⟨f, fm, fa⟩ := missing a; obtain ⟨g, gm, gb⟩ := missing b
  have meet (i j : G.edgeSet) (mi : x ∈ i.val) (mj : x ∈ j.val) :=
    (map_touch F i j).mpr (show touch i.val j.val from ⟨x, mi, mj⟩)
  obtain ⟨u, ue, uf⟩ := meet e f em fm; rw [ee, Sym2.mem_iff] at ue
  have bf : b ∈ (F f).val := by rcases ue with rfl | rfl <;> tauto
  obtain ⟨v, ve, vg⟩ := meet e g em gm; rw [ee, Sym2.mem_iff] at ve
  have ag : a ∈ (F g).val := by rcases ve with rfl | rfl <;> tauto
  let c := Sym2.Mem.other bf; let d := Sym2.Mem.other ag
  have ff : (F f).val = s(b, c) := (Sym2.other_spec bf).symm
  have gg : (F g).val = s(a, d) := (Sym2.other_spec ag).symm
  have bc := (H.edge_other_ne (F f).prop bf).symm; change b ≠ c at bc
  rw [ff, Sym2.mem_iff] at fa; rw [gg, Sym2.mem_iff] at gb
  have cross := meet f g fm gm; rw [ff, gg, meet_mk] at cross
  have cd : c = d := by grind only
  exact ⟨x, e, f, g, a, b, c, ab, bc, by grind only, em, fm, gm, ee, ff,
    gg.trans (by rw [← cd, Sym2.eq_swap])⟩

private def even3 (A B C : Prop) := (¬A ∧ ¬B ∧ ¬C) ∨ (A ∧ B ∧ ¬C) ∨ (A ∧ ¬B ∧ C) ∨ (¬A ∧ B ∧ C)
private lemma triangle_meets {U : Type*} (a b c : U) (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (z : Sym2 U) (h₁ : z ≠ s(a, b)) (h₂ : z ≠ s(b, c)) (h₃ : z ≠ s(c, a)) :
    even3 (touch z s(a, b)) (touch z s(b, c)) (touch z s(c, a)) := by
  obtain ⟨i, j⟩ := z
  change s(i, j) ≠ s(a, b) at h₁; change s(i, j) ≠ s(b, c) at h₂; change s(i, j) ≠ s(c, a) at h₃
  rw [ne_eq, Sym2.eq_iff] at h₁ h₂ h₃
  simp only [meet_mk, even3]; grind (splits := 30) only

private lemma four_of_bad (F : G.lineGraph ≃g H.lineGraph) (gcon : G.Connected)
    {x} {e f g : G.edgeSet} {a b c : W} (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a)
    (em : x ∈ e.val) (fm : x ∈ f.val) (gm : x ∈ g.val)
    (ee : (F e).val = s(a, b)) (ff : (F f).val = s(b, c)) (gg : (F g).val = s(c, a)) :
    ∃ u v w, x ≠ u ∧ x ≠ v ∧ x ≠ w ∧ u ≠ v ∧ v ≠ w ∧ w ≠ u ∧
      G.Adj x u ∧ G.Adj x v ∧ G.Adj x w ∧ ∀ y, y = x ∨ y = u ∨ y = v ∨ y = w := by
  let u := Sym2.Mem.other em; let v := Sym2.Mem.other fm; let w := Sym2.Mem.other gm
  have sp : e.val = s(x, u) := (Sym2.other_spec em).symm
  have sq : f.val = s(x, v) := (Sym2.other_spec fm).symm
  have st : g.val = s(x, w) := (Sym2.other_spec gm).symm
  have a₁ : G.Adj x u := G.mem_edgeSet.mp (sp ▸ e.prop)
  have a₂ : G.Adj x v := G.mem_edgeSet.mp (sq ▸ f.prop)
  have a₃ : G.Adj x w := G.mem_edgeSet.mp (st ▸ g.prop)
  have uv : u ≠ v := by
    intro h; have z : e = f := Subtype.ext (by rw [sp, sq, h])
    rw [z, ff, Sym2.eq_iff] at ee; grind only
  have vw : v ≠ w := by
    intro h; have z : f = g := Subtype.ext (by rw [sq, st, h])
    rw [z, gg, Sym2.eq_iff] at ff; grind only
  have wu : w ≠ u := by
    intro h; have z : g = e := Subtype.ext (by rw [st, sp, h])
    rw [z, ee, Sym2.eq_iff] at gg; grind only
  refine ⟨u, v, w, a₁.ne, a₂.ne, a₃.ne, uv, vw, wu, a₁, a₂, a₃, ?_⟩
  apply closed_all gcon {y | y = x ∨ y = u ∨ y = v ∨ y = w} ⟨x, Or.inl rfl⟩
  intro y mem z edge; by_contra outside; change ¬(z = x ∨ z = u ∨ z = v ∨ z = w) at outside
  let l : G.edgeSet := ⟨s(y, z), edge⟩
  have diff (i : G.edgeSet) {k} (eq : i.val = s(x, k)) (nk : z ≠ k) : F l ≠ F i := by
    intro h; have q : s(y, z) = i.val := congrArg Subtype.val (F.injective h)
    rw [eq, Sym2.eq_iff] at q; grind only
  have D₁ := diff e sp (by tauto); have D₂ := diff f sq (by tauto); have D₃ := diff g st (by tauto)
  have p := triangle_meets a b c ab bc ca (F l).val
    (fun h => D₁ (Subtype.ext (h.trans ee.symm)))
    (fun h => D₂ (Subtype.ext (h.trans ff.symm))) (fun h => D₃ (Subtype.ext (h.trans gg.symm)))
  rw [← ee, ← ff, ← gg] at p; simp only [even3, map_touch, sp, sq, st] at p
  change even3 (touch s(y, z) s(x, u)) (touch s(y, z) s(x, v)) (touch s(y, z) s(x, w)) at p
  simp only [even3, meet_mk] at p; change y = x ∨ y = u ∨ y = v ∨ y = w at mem
  have xu := a₁.ne; have xv := a₂.ne; have xw := a₃.ne; grind only

private lemma four_full [Fintype V] (small : Fintype.card V ≤ 4) {a b c d : V}
    (h₁ : a ≠ b) (h₂ : a ≠ c) (h₃ : a ≠ d) (h₄ : b ≠ c) (h₅ : b ≠ d) (h₆ : c ≠ d) :
    ∀ x, x = a ∨ x = b ∨ x = c ∨ x = d := by
  classical
  let S : Finset V := {a, b, c, d}; have card : S.card = 4 := by simp [S, h₁, h₂, h₃, h₄, h₅, h₆]
  have eq : S = univ := eq_univ_of_card S (le_antisymm S.card_le_univ (card ▸ small))
  intro x; have mem : x ∈ S := eq ▸ mem_univ _; simpa [S] using mem

-- On at most four vertices, two disjoint edges already use up the vertex set.
private lemma match_meet [Fintype V] (small : Fintype.card V ≤ 4) (e f k : G.edgeSet)
    (dis : ¬touch e.val f.val) (diff : k ≠ f) : touch e.val k.val := by
  classical
  obtain ⟨⟨a, b⟩, ab⟩ := e; obtain ⟨⟨c, d⟩, cd⟩ := f; obtain ⟨⟨u, v⟩, uv⟩ := k
  change ¬touch s(a, b) s(c, d) at dis; rw [meet_mk] at dis
  have all := four_full small (G.mem_edgeSet.mp ab).ne (by tauto : a ≠ c) (by tauto : a ≠ d)
    (by tauto : b ≠ c) (by tauto : b ≠ d) (G.mem_edgeSet.mp cd).ne
  change touch s(a, b) s(u, v); rw [meet_mk]; by_contra no; apply diff; apply Subtype.ext
  change s(u, v) = s(c, d); rw [Sym2.eq_iff]
  have h := all u; have j := all v; have := (G.mem_edgeSet.mp uv).ne; grind only

private lemma triangle_reach [Fintype V] (small : Fintype.card V ≤ 4)
    (F : G.lineGraph ≃g H.lineGraph)
    (h : H.Connected) {a b c d : W} (bc : H.Adj b c) (ad : H.Adj a d)
    (ab : a ≠ b) (ac : a ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    ∀ z, z = a ∨ z = b ∨ z = c ∨ z = d := by
  let e : H.edgeSet := ⟨s(a, d), ad⟩; let f : H.edgeSet := ⟨s(b, c), bc⟩
  have dis : ¬touch e.val f.val := by change ¬touch s(a, d) s(b, c); rw [meet_mk]; grind only
  have rule (i j k : H.edgeSet) (no : ¬touch i.val j.val) (ne : k ≠ j) : touch i.val k.val :=
    (map_touch F.symm i k).mp (match_meet small _ _ _
      (fun t => no ((map_touch F.symm i j).mp t)) (fun eq => ne (F.symm.injective eq)))
  apply closed_all h {z | z = a ∨ z = b ∨ z = c ∨ z = d} ⟨a, Or.inl rfl⟩
  intro x _ z xz; let k : H.edgeSet := ⟨s(x, z), xz⟩
  by_cases ke : k = e
  · have p : s(x, z) = s(a, d) := congrArg Subtype.val ke; rw [Sym2.eq_iff] at p
    change _ ∨ _ ∨ _ ∨ _; grind only
  by_cases kf : k = f
  · have p : s(x, z) = s(b, c) := congrArg Subtype.val kf; rw [Sym2.eq_iff] at p
    change _ ∨ _ ∨ _ ∨ _; grind only
  have one := rule _ _ k dis kf
  have two := rule f e k (fun ⟨w, m, n⟩ => dis ⟨w, n, m⟩) ke
  change touch s(a, d) s(x, z) at one; change touch s(b, c) s(x, z) at two
  rw [meet_mk] at one two; change z = a ∨ z = b ∨ z = c ∨ z = d; grind only

-- A four-vertex graph with a universal vertex consists of that hub, its three
-- spokes, and any subset of the three possible rim edges. The flags in order are
-- for 12, 13 and 23. The hub has label 0.
private def cone (p : Fin 3 → Bool) : SimpleGraph (Fin 4) where
  Adj i j := i ≠ j ∧ (i = 0 ∨ j = 0 ∨
    (if i.val + j.val = 3 then p 0 else if i.val + j.val = 4 then p 1 else p 2) = true)
  symm := ⟨fun i j h => by simpa [ne_comm, add_comm, or_left_comm, or_comm, or_assoc] using h⟩
  loopless := ⟨fun _ h => h.1 rfl⟩
private instance (p : Fin 3 → Bool) : DecidableRel (cone p).Adj := fun i j =>
  inferInstanceAs (Decidable (i ≠ j ∧ (i = 0 ∨ j = 0 ∨
    (if i.val + j.val = 3 then p 0 else if i.val + j.val = 4 then p 1 else p 2) = true)))

private lemma cone_rep (x a b c : V) (xa : G.Adj x a) (xb : G.Adj x b) (xc : G.Adj x c)
    (ab : a ≠ b) (bc : b ≠ c) (ca : c ≠ a) (all : ∀ y, y = x ∨ y = a ∨ y = b ∨ y = c) :
    ∃ p, Nonempty (cone p ≃g G) := by
  classical
  let v : Fin 4 → V := ![x, a, b, c]
  have inj : Injective v := by
    intro i j eq; have h₁ := xa.ne; have h₂ := xb.ne; have h₃ := xc.ne
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm]
  have onto : Surjective v := by
    intro y; rcases all y with rfl | rfl | rfl | rfl
    exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
  let p : Fin 3 → Bool := ![decide (G.Adj a b), decide (G.Adj a c), decide (G.Adj b c)]
  refine ⟨p, ⟨{ toEquiv := Equiv.ofBijective v ⟨inj, onto⟩, map_rel_iff' := ?_ }⟩⟩
  intro i j; change G.Adj (v i) (v j) ↔ (cone p).Adj i j
  fin_cases i <;> fin_cases j <;>
    simp [cone, p, v, xa, xb, xc, xa.symm, xb.symm, xc.symm, G.adj_comm]

-- Enumerate just the six permutations of the three leaves, fixing the hub.
private def reorder : Fin 6 → Fin 4 → Fin 4 :=
  ![![0, 1, 2, 3], ![0, 1, 3, 2], ![0, 2, 1, 3], ![0, 2, 3, 1], ![0, 3, 1, 2], ![0, 3, 2, 1]]
private lemma cone_iso {p q : Fin 3 → Bool}
    (eq : Nat.card (cone p).edgeSet = Nat.card (cone q).edgeSet) : Nonempty (cone p ≃g cone q) := by
  let weight (b : Fin 3 → Bool) := (univ.filter fun i => b i).card
  have count : ∀ b : Fin 3 → Bool, Fintype.card (cone b).edgeSet = 3 + weight b := by decide +kernel
  have check : ∀ p q : Fin 3 → Bool, weight p = weight q → ∃ k : Fin 6,
      ∀ i j : Fin 4, (cone q).Adj (reorder k i) (reorder k j) ↔ (cone p).Adj i j := by
    decide +kernel
  have bij : ∀ k, Bijective (reorder k) := by decide +kernel
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, count, count] at eq
  obtain ⟨k, h⟩ := check p q (by omega)
  exact ⟨{ toEquiv := Equiv.ofBijective _ (bij k), map_rel_iff' := fun {i j} => h i j }⟩

/-- **The triangle and the three-leaf star.** These are the standard complete graph on
three vertices and Mathlib's star at vertex zero on four vertices, in either order.

Source: Hassler Whitney, *Congruent graphs and the connectivity of graphs* (1932; not read; unverified); Cuypers, [abstract and §1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1). -/
@[expose] public def Exceptional (G : SimpleGraph V) (H : SimpleGraph W) :=
  (Nonempty (G ≃g completeGraph (Fin 3)) ∧ Nonempty (H ≃g starGraph (0 : Fin 4))) ∨
  (Nonempty (G ≃g starGraph (0 : Fin 4)) ∧ Nonempty (H ≃g completeGraph (Fin 3)))

private lemma triangle_rep {a b c : W} (ab : H.Adj a b) (bc : H.Adj b c) (ca : H.Adj c a)
    (all : ∀ x, x = a ∨ x = b ∨ x = c) : Nonempty (completeGraph (Fin 3) ≃g H) := by
  let v : Fin 3 → W := ![a, b, c]
  have inj : Injective v := by
    intro i j eq; have h₁ := ab.ne; have h₂ := bc.ne; have h₃ := ca.ne
    fin_cases i <;> fin_cases j <;> simp_all [v, Ne.symm]
  have onto : Surjective v := by
    intro x; rcases all x with rfl | rfl | rfl; exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩]
  refine ⟨{ toEquiv := Equiv.ofBijective v ⟨inj, onto⟩, map_rel_iff' := ?_ }⟩
  intro i j; change H.Adj (v i) (v j) ↔ i ≠ j
  fin_cases i <;> fin_cases j <;> simp [v, ab, bc, ca, ab.symm, bc.symm, ca.symm]

private def complete_iso {A B : Type*} (e : A ≃ B) : completeGraph A ≃g completeGraph B :=
  { toEquiv := e, map_rel_iff' := by intro i j; exact e.injective.ne_iff }

private lemma tiny_complete [Fintype V] (g : G.Connected) (tiny : Fintype.card V ≤ 2) : G = ⊤ := by
  classical
  ext x y; change G.Adj x y ↔ x ≠ y; refine ⟨Adj.ne, fun ne => ?_⟩
  obtain ⟨v, adj⟩ := (g x y).nonempty_neighborSet_left ne; have xv := adj.ne
  by_contra no; have vy : v ≠ y := fun eq => no (eq ▸ adj)
  have le := (insert x ({v, y} : Finset V)).card_le_univ
  simp [xv, ne, vy] at le; omega

private lemma tiny [Fintype V] [Finite W] (g : G.Connected) (h : H.Connected)
    (F : G.lineGraph ≃g H.lineGraph)
    (small : Fintype.card V ≤ 2) : Nonempty (G ≃g H) := by
  classical
  let _ := Fintype.ofFinite W
  let _ := g.nonempty; let _ := h.nonempty
  have gtop := tiny_complete g small
  have cg : Fintype.card G.edgeSet = (Fintype.card V).choose 2 := by
    rw [← Nat.card_eq_fintype_card (α := G.edgeSet), gtop, Nat.card_eq_fintype_card,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have same := Fintype.card_congr F.toEquiv
  have n := Fintype.card_pos (α := V); have m := Fintype.card_pos (α := W)
  have eg : Fintype.card G.edgeSet ≤ 1 := by
    rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with e | e <;> simp [cg, e]
  have l := h.card_vert_le_card_edgeSet_add_one; simp only [Nat.card_eq_fintype_card] at l
  have small' : Fintype.card W ≤ 2 := by omega
  have htop := tiny_complete h small'
  have ch : Fintype.card H.edgeSet = (Fintype.card W).choose 2 := by
    rw [← Nat.card_eq_fintype_card (α := H.edgeSet), htop, Nat.card_eq_fintype_card,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two]
  have eq : Fintype.card V = Fintype.card W := by
    have he := cg.symm.trans (same.trans ch)
    rcases (show Fintype.card V = 1 ∨ Fintype.card V = 2 by omega) with e | e <;>
      rcases (show Fintype.card W = 1 ∨ Fintype.card W = 2 by omega) with j | j <;>
        rw [e, j] at he ⊢ <;> contradiction
  rw [gtop, htop]; exact ⟨complete_iso (Fintype.equivOfCardEq eq)⟩

private lemma cone_zero : cone (fun _ => false) = starGraph (0 : Fin 4) := by
  ext i j; rw [starGraph_adj]; change (_ ∧ (_ ∨ _ ∨ _)) ↔ _; simp

private lemma roots_of_bad [Finite V] (gcon : G.Connected) (hcon : H.Connected)
    (F : G.lineGraph ≃g H.lineGraph) (bad : ¬PreservesStars F) :
    Nonempty (G ≃g H) ∨ Exceptional G H := by
  classical
  let _ := Fintype.ofFinite V
  obtain ⟨x, e, f, g, a, b, c, ab, bc, ca, me, mf, mg, ee, ff, gg⟩ := obstruction F hcon bad
  obtain ⟨u, v, w, _, _, _, uv, vw, wu, xu, xv, xw, all⟩ :=
    four_of_bad F gcon ab bc ca me mf mg ee ff gg
  obtain ⟨P, ⟨iG⟩⟩ := cone_rep x u v w xu xv xw uv vw wu all
  have small : Fintype.card V ≤ 4 := by rw [← Fintype.card_congr iG.toEquiv, Fintype.card_fin]
  have E : Nat.card (cone P).edgeSet = Nat.card H.edgeSet :=
    (Nat.card_congr iG.mapEdgeSet).trans (Nat.card_congr F.toEquiv)
  have hab : H.Adj a b := H.mem_edgeSet.mp (ee ▸ (F e).prop)
  have hbc : H.Adj b c := H.mem_edgeSet.mp (ff ▸ (F f).prop)
  have hca : H.Adj c a := H.mem_edgeSet.mp (gg ▸ (F g).prop)
  by_cases only3 : ∀ z, z = a ∨ z = b ∨ z = c
  · obtain ⟨iH⟩ := triangle_rep hab hbc hca only3
    have eq : Nat.card (completeGraph (Fin 3)).edgeSet
      = Nat.card (cone (fun _ => false)).edgeSet := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]; decide +kernel
    obtain ⟨k⟩ := cone_iso (E.trans ((Nat.card_congr iH.mapEdgeSet).symm.trans eq))
    rw [cone_zero] at k; exact Or.inr (Or.inr ⟨⟨iG.symm.trans k⟩, ⟨iH.symm⟩⟩)
  · have boundary : ∃ i, (i = a ∨ i = b ∨ i = c) ∧ ∃ d, H.Adj i d ∧ ¬(d = a ∨ d = b ∨ d = c) := by
      by_contra! no; apply only3
      apply closed_all hcon {y | y = a ∨ y = b ∨ y = c} ⟨a, Or.inl rfl⟩; exact no
    obtain ⟨i, inside, d, adj, out⟩ := boundary
    have finish {α β γ : W} (ab : H.Adj α β) (bc : H.Adj β γ) (ca : H.Adj γ α)
        (ad : H.Adj α d) (notB : β ≠ d) (notC : γ ≠ d) : Nonempty (G ≃g H) := by
      have covered := triangle_reach small F hcon bc ad ab.ne ca.ne.symm notB notC
      obtain ⟨Q, ⟨iH⟩⟩ := cone_rep α β γ d ab ca.symm ad bc.ne notC notB.symm covered
      obtain ⟨k⟩ := cone_iso (E.trans (Nat.card_congr iH.mapEdgeSet).symm)
      exact ⟨(iG.symm.trans k).trans iH⟩
    left; rcases inside with rfl | rfl | rfl
    · exact finish hab hbc hca adj (by grind only) (by grind only)
    · exact finish hbc hca hab adj (by grind only) (by grind only)
    · exact finish hca hab hbc adj (by grind only) (by grind only)

/-- **Whitney's line-graph root uniqueness theorem.** Two finite connected simple
roots with isomorphic line graphs are isomorphic, except possibly for the triangle and
the claw in either order. The conclusion does not require the root isomorphism to
induce the particular edge isomorphism supplied as input.

Source: Hassler Whitney, *Congruent graphs and the connectivity of graphs* (1932; not read; unverified); Cuypers, [abstract and §1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), the root-isomorphism question. -/
public theorem whitney [Finite V] [Finite W] (g : G.Connected) (h : H.Connected)
    (F : G.lineGraph ≃g H.lineGraph) : Nonempty (G ≃g H) ∨ Exceptional G H := by
  classical
  let _ := Fintype.ofFinite V; let _ := Fintype.ofFinite W
  by_cases sm : Fintype.card V ≤ 2; · exact Or.inl (tiny g h F sm)
  by_cases sn : Fintype.card W ≤ 2; · obtain ⟨i⟩ := tiny h g F.symm sn; exact Or.inl ⟨i.symm⟩
  by_cases good : PreservesStars F; swap; · exact roots_of_bad g h F good
  by_cases rev : PreservesStars F.symm
  · obtain ⟨i, _⟩ := induced_of_preserves g h (by omega) (by omega) F good rev; exact Or.inl ⟨i⟩
  · rcases roots_of_bad h g F.symm rev with back | ex
    · obtain ⟨i⟩ := back; exact Or.inl ⟨i.symm⟩
    · right; unfold Exceptional at *; tauto

private lemma iso_inc {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) (x : V) (e : G.edgeSet) :
    f x ∈ (f.lineGraph e).val ↔ x ∈ e.val := by
  obtain ⟨⟨a, b⟩, h⟩ := e; change f x ∈ s(f a, f b) ↔ x ∈ s(a, b)
  simp only [Sym2.mem_iff, f.injective.eq_iff]

/-- **Sharp test for lifting a particular edge isomorphism.** For connected roots of
order at least three the edge isomorphism is induced by a unique vertex isomorphism
exactly when it preserves stars in both directions. This is distinct from merely asking
whether the two roots are isomorphic.

Source: Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), the edge map induced by a vertex isomorphism; this star test is proved here. -/
public theorem prescribed_iff [Fintype V] [Fintype W] (g : G.Connected) (h : H.Connected)
    (gv : 3 ≤ Fintype.card V) (hv : 3 ≤ Fintype.card W) (F : G.lineGraph ≃g H.lineGraph) :
    (∃! f : G ≃g H, f.lineGraph = F) ↔ PreservesStars F ∧ PreservesStars F.symm := by
  constructor
  · rintro ⟨f, rfl, _⟩; refine ⟨fun x => ⟨f x, fun e m => (iso_inc f x e).mpr m⟩, ?_⟩
    intro y; refine ⟨f.symm y, ?_⟩; intro e m
    apply (iso_inc f (f.symm y) (f.lineGraph.symm e)).mp; simpa using m
  · rintro ⟨fw, bw⟩; obtain ⟨f, eq⟩ := induced_of_preserves g h gv hv F fw bw
    refine ⟨f, eq, ?_⟩; intro j je; apply RelIso.ext; intro x; apply sig_inj h hv
    apply Set.ext; intro e; obtain ⟨d, rfl⟩ := F.surjective e
    change j x ∈ (F d).val ↔ f x ∈ (F d).val
    exact (je ▸ iso_inc j x d).trans (eq ▸ (iso_inc f x d).symm)

private lemma four_if_fails [Fintype V] (g : G.Connected) (h : H.Connected)
    (F : G.lineGraph ≃g H.lineGraph)
    (bad : ¬PreservesStars F) : Fintype.card V = 4 := by
  obtain ⟨x, e, f, k, a, b, c, ab, bc, ca, me, mf, mk, ee, ff, kk⟩ := obstruction F h bad
  obtain ⟨u, v, w, _, _, _, uv, vw, wu, xu, xv, xw, all⟩ :=
    four_of_bad F g ab bc ca me mf mk ee ff kk
  obtain ⟨_, ⟨i⟩⟩ := cone_rep x u v w xu xv xw uv vw wu all
  rw [← Fintype.card_congr i.toEquiv]; exact Fintype.card_fin _

/-- **Five-vertex lifting theorem.** If both connected roots have at least five
vertices, their specified line-graph isomorphism is induced by exactly one root isomorphism.

Source: Cuypers, [§2, Proposition 2.4(i), pp. 4–5](https://arxiv.org/pdf/2105.08610v1#page=5), for the one-intersection line graphs of connected multigraphs when neither root has order four. The finite simple-graph statement here assumes at least five vertices in each root. -/
public theorem unique_lift [Fintype V] [Fintype W] (g : G.Connected) (h : H.Connected)
    (gv : 5 ≤ Fintype.card V) (hv : 5 ≤ Fintype.card W) (F : G.lineGraph ≃g H.lineGraph) :
    ∃! f : G ≃g H, f.lineGraph = F := by
  apply (prescribed_iff g h (by omega) (by omega) F).mpr; constructor
  · by_contra bad; have := four_if_fails g h F bad; omega
  · by_contra bad; have := four_if_fails h g F.symm bad; omega

private abbrev triangle := completeGraph (Fin 3)
private abbrev claw := starGraph (0 : Fin 4)

/-- **Why Whitney's exception is necessary.** Both the triangle and the three-leaf
star have three pairwise incident edges, hence isomorphic line graphs, but the roots
have different numbers of vertices.

Source: Whitney, *Congruent graphs and the connectivity of graphs* (1932; not read; unverified); Cuypers, [abstract and §1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), the exceptional pair. -/
public theorem exceptional_pair :
    Nonempty ((completeGraph (Fin 3)).lineGraph ≃g (starGraph (0 : Fin 4)).lineGraph) ∧
    ¬Nonempty (completeGraph (Fin 3) ≃g starGraph (0 : Fin 4)) := by
  have comp {A} {Q : SimpleGraph A} (all : ∀ e f : Q.edgeSet, touch e.val f.val) :
      Q.lineGraph = ⊤ := by
    ext i j; change Q.lineGraph.Adj i j ↔ i ≠ j; rw [lineGraph_adj_iff_exists]
    exact and_iff_left (all i j)
  have tri : triangle.lineGraph = ⊤ := comp (by
    change ∀ e f : triangle.edgeSet, ∃ x : Fin 3, x ∈ e.val ∧ x ∈ f.val; decide +kernel)
  have star : claw.lineGraph = ⊤ := comp (by
    change ∀ e f : claw.edgeSet, ∃ x : Fin 4, x ∈ e.val ∧ x ∈ f.val; decide +kernel)
  change Nonempty (triangle.lineGraph ≃g claw.lineGraph) ∧ _
  constructor
  · rw [tri, star]; exact ⟨complete_iso (Fintype.equivOfCardEq (by decide +kernel))⟩
  · rintro ⟨i⟩; have eq := Fintype.card_congr i.toEquiv; simp at eq

/-- **Exactly when two finite connected simple roots give isomorphic line graphs.**
Their line graphs are isomorphic if and only if the roots are isomorphic or are a triangle
and a three-leaf star, in either order. This classifies the roots, not prescribed edge maps.

Source: Whitney, *Congruent graphs and the connectivity of graphs* (1932; not read; unverified); Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), the root-isomorphism formulation. -/
public theorem line_iso_iff [Finite V] [Finite W] (g : G.Connected) (h : H.Connected) :
    Nonempty (G.lineGraph ≃g H.lineGraph) ↔ Nonempty (G ≃g H) ∨ Exceptional G H := by
  constructor
  · rintro ⟨F⟩; exact whitney g h F
  · intro why; rcases why with same | ex
    · obtain ⟨i⟩ := same; exact ⟨i.lineGraph⟩
    · obtain ⟨mid⟩ := exceptional_pair.1; rcases ex with ⟨⟨a⟩, ⟨b⟩⟩ | ⟨⟨a⟩, ⟨b⟩⟩
      · exact ⟨(a.lineGraph.trans mid).trans b.symm.lineGraph⟩
      · exact ⟨(a.lineGraph.trans mid.symm).trans b.symm.lineGraph⟩

/-- **Finite star test for a given line-graph isomorphism.** At each source vertex,
test whether the images of its incident edges have a common target endpoint. This checks one
direction; it assumes the edge bijection is already an isomorphism of line graphs.

Source: Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), incidence of line-graph edges; the checker and its verification are derived here. -/
@[expose] public def checkStars [Fintype V] [Fintype W] [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq W]
    (F : G.lineGraph ≃g H.lineGraph) :=
  decide (∀ x : V, ∃ y : W, ∀ e : G.edgeSet, x ∈ e.val → y ∈ (F e).val)

/-- **Correctness of the finite star test.** A true result supplies exactly the
star-preservation property used in the reconstruction theorem.

Source: Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1); verification of the finite check. -/
public theorem checkStars_spec [Fintype V] [Fintype W] [Fintype G.edgeSet]
    [DecidableEq V] [DecidableEq W]
    (F : G.lineGraph ≃g H.lineGraph) : checkStars F = true ↔ PreservesStars F := decide_eq_true_iff

/-- **Induced edge maps preserve all vertex stars.** The common image endpoint of the
edges through `x` is the vertex image of `x` itself, regardless of its degree.

Source: Cuypers, [§1, p. 1](https://arxiv.org/pdf/2105.08610v1#page=1), the induced map on edges. -/
public theorem iso_preserves (f : G ≃g H) : PreservesStars f.lineGraph :=
  fun x => ⟨f x, fun e m => (iso_inc f x e).mpr m⟩

/-- **Explicit obstruction to star preservation.** For a line-graph isomorphism with a
connected target root, star preservation fails exactly when three edges through one source
vertex map to the three sides of a triangle. The roots themselves can still be isomorphic.

Source: Cuypers, [§1, p. 1 and §2, pp. 4–5](https://arxiv.org/pdf/2105.08610v1#page=5), incidence reconstruction and the small-order issue; the certificate equivalence is proved here. -/
public theorem obstruction_iff (F : G.lineGraph ≃g H.lineGraph) (h : H.Connected) :
    ¬PreservesStars F ↔ ∃ (x : V) (e f g : G.edgeSet) (a b c : W), a ≠ b ∧ b ≠ c ∧ c ≠ a ∧
      x ∈ e.val ∧ x ∈ f.val ∧ x ∈ g.val ∧ (F e).val = s(a, b) ∧ (F f).val = s(b, c)
        ∧ (F g).val = s(c, a) := by
  refine ⟨obstruction F h, ?_⟩
  rintro ⟨x, e, f, g, a, b, c, ab, bc, ca, me, mf, mg, ee, ff, gg⟩ preserves
  obtain ⟨y, star⟩ := preserves x; have i := star e me; have j := star f mf; have k := star g mg
  rw [ee, Sym2.mem_iff] at i; rw [ff, Sym2.mem_iff] at j; rw [gg, Sym2.mem_iff] at k; grind only

/-- **It suffices that one root have at least five vertices.** For finite connected
simple roots, if the source root has at least five vertices, the specified line-graph
isomorphism has exactly one lift to a root isomorphism. Exchanging the roots gives the
corresponding assertion when the target root has at least five vertices.

Source: Cuypers, [§2, Proposition 2.4(i), pp. 4–5](https://arxiv.org/pdf/2105.08610v1#page=5), for lifting away from four-vertex roots. The one-sided size hypothesis here follows from the root classification. -/
public theorem unique_lift_of_large [Fintype V] [Finite W] (g : G.Connected) (h : H.Connected)
    (gv : 5 ≤ Fintype.card V) (F : G.lineGraph ≃g H.lineGraph) :
    ∃! i : G ≃g H, i.lineGraph = F := by
  let _ := Fintype.ofFinite W
  rcases whitney g h F with same | ex
  · obtain ⟨i⟩ := same; exact unique_lift g h gv ((Fintype.card_congr i.toEquiv) ▸ gv) F
  · rcases ex with ⟨⟨i⟩, _⟩ | ⟨⟨i⟩, _⟩ <;> have eq := Fintype.card_congr i.toEquiv <;>
      simp only [Fintype.card_fin] at eq <;> omega

end SimpleGraph.WhitneyRoot

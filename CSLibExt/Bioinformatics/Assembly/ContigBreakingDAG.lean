/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.List.Infix
public import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Find

/-!
# Sufficient breaking sets in directed acyclic graphs

Lam, Hall, Clum and Rao, *BIGMAC: breaking inaccurate genomes and merging assembled contigs
for long read metagenomic assembly* (2016), Propositions 1 and 4,
<https://doi.org/10.1186/s12859-016-1288-y>. Vertices are the alphabet, so tests for agreement
use contiguous vertex words, not edge identifiers. `Digraph` gives at most one edge between
ordered endpoints. A strict topological rank excludes cycles. Sources and sinks have degree
one on their nonempty side; interior vertices are balanced. No contraction hypothesis is needed
in this restricted model. The parallel-edge case and running time are not addressed.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Assembly.ContigBreaking

variable {V : Type*}

/-- Predecessors and successors are vertices, not edge copies. -/
abbrev Pred (G : Digraph V) (v : V) := {x // G.Adj x v}

/-- The outgoing neighbors of a vertex. -/
abbrev Succ (G : Digraph V) (v : V) := {y // G.Adj v y}

/-- A vertex with no incoming edge. -/
def Source (G : Digraph V) (v : V) : Prop := ∀ x, ¬G.Adj x v

/-- A vertex with no outgoing edge. -/
def Sink (G : Digraph V) (v : V) : Prop := ∀ y, ¬G.Adj v y

/-- A topologically ranked simple digraph with no isolates, unit terminals and balanced interior. -/
structure Network (G : Digraph V) [Fintype V] where
  /-- A topological numbering; unrelated vertices may share a rank. -/
  rank : V → Fin (Fintype.card V)
  /-- Each edge increases the rank strictly. -/
  rising : ∀ {a b}, G.Adj a b → rank a < rank b
  /-- A source has precisely one outgoing edge (in particular it is not isolated). -/
  atSource : ∀ v, Source G v → Nat.card (Succ G v) = 1
  /-- A sink has precisely one incoming edge. -/
  atSink : ∀ v, Sink G v → Nat.card (Pred G v) = 1
  /-- At a nonterminal, the incoming and outgoing degrees agree. -/
  balance : ∀ v, ¬Source G v → ¬Sink G v → Nat.card (Pred G v) = Nat.card (Succ G v)

/-- A cover consists of actual nontrivial source–sink walks. For every edge there is a unique
pair of contexts in all the walks: both missing edges and repeated occurrences are excluded. -/
structure Cover (G : Digraph V) where
  /-- Spelled vertex words. -/
  paths : Set (List V)
  /-- No length-zero trails or nonterminal endpoints. -/
  valid : ∀ w ∈ paths, 2 ≤ w.length ∧ w.IsChain G.Adj ∧
    (∀ a ∈ w.head?, Source G a) ∧ (∀ b ∈ w.getLast?, Sink G b)
  /-- The words partition the edge occurrences. -/
  partition : ∀ a b, G.Adj a b → ∃! p : List V × List V, p.1 ++ a :: b :: p.2 ∈ paths

private def Half (stop : V → Prop) (turn : V → V → V → Prop) (a b : V) : List V → Prop
  | [] => stop b
  | c :: cs => turn a b c ∧ Half stop turn b c cs

private theorem half_unique {adj : V → V → Prop} {stop : V → Prop}
    {turn : V → V → V → Prop} (measure : V → ℕ)
    (step : ∀ a b, adj a b → ¬stop b → ∃! c, turn a b c)
    (next : ∀ {a b c}, turn a b c → adj b c ∧ ¬stop b ∧ measure c < measure b)
    (a b : V) (hab : adj a b) : ∃! cs, Half stop turn a b cs := by
  classical
  by_cases hb : stop b
  · refine ⟨[], hb, ?_⟩
    rintro (_ | ⟨c, cs⟩) h
    · rfl
    · exact ((next h.1).2.1 hb).elim
  · obtain ⟨c, hc, hcu⟩ := step a b hab hb
    have hlt := (next hc).2.2
    obtain ⟨cs, hcs, hcsu⟩ := half_unique measure step next b c (next hc).1
    refine ⟨c :: cs, ⟨hc, hcs⟩, ?_⟩
    rintro (_ | ⟨d, ds⟩) h
    · exact (hb h).elim
    · obtain rfl := hcu d h.1
      rw [hcsu ds h.2]
termination_by measure b

private def StartPaths (G : Digraph V) (T : V → V → V → Prop) : Set (List V) :=
  {w | ∃ a b s, w = a :: b :: s ∧ Source G a ∧ G.Adj a b ∧ Half (Sink G) T a b s}

private theorem contexts_iff {G : Digraph V} {T : V → V → V → Prop}
    (incident : ∀ {a b c}, T a b c → G.Adj a b ∧ G.Adj b c)
    (p : List V) (a b : V) (s : List V) :
    p ++ a :: b :: s ∈ StartPaths G T ↔
      Half (Source G) (fun z y x ↦ T x y z) b a p.reverse ∧ G.Adj a b ∧ Half (Sink G) T a b s := by
  induction p using List.reverseRecOn generalizing a b s with
  | nil => simp [StartPaths, Half]
  | append_singleton p x ih =>
    simp only [List.append_assoc, List.singleton_append, List.reverse_append,
      List.reverse_singleton] at *
    rw [ih]
    change (_ ∧ G.Adj x a ∧ T x a b ∧ _) ↔ ((T x a b ∧ _) ∧ G.Adj a b ∧ _)
    exact ⟨fun ⟨hl, _, ht, hr⟩ ↦ ⟨⟨ht, hl⟩, (incident ht).2, hr⟩,
      fun ⟨⟨ht, hl⟩, _, hr⟩ ↦ ⟨hl, (incident ht).1, ht, hr⟩⟩

private theorem half_valid {G : Digraph V} {T : V → V → V → Prop}
    (inc : ∀ {a b c}, T a b c → G.Adj b c) {a b : V} {s : List V}
    (h : Half (Sink G) T a b s) : (b :: s).IsChain G.Adj ∧ (∀ z ∈ (b :: s).getLast?, Sink G z) := by
  induction s generalizing a b with
  | nil => simpa using (show Sink G b from h)
  | cons c cs ih =>
    obtain ⟨hw, hs⟩ := ih h.2
    exact ⟨.cons_cons (inc h.1) hw, hs⟩

private theorem notSource {G : Digraph V} {a b : V} (h : G.Adj a b) : ¬Source G b :=
  fun hs ↦ hs a h

private theorem notSink {G : Digraph V} {a b : V} (h : G.Adj a b) : ¬Sink G a :=
  fun hs ↦ hs b h

private abbrev Wiring (G : Digraph V) :=
  ∀ v, ¬Source G v → ¬Sink G v → Pred G v ≃ Succ G v

private noncomputable def wiring {G : Digraph V} [Fintype V] (N : Network G) : Wiring G := by
  classical
  intro v hi ho
  exact Fintype.equivOfCardEq (by simpa only [Nat.card_eq_fintype_card] using N.balance v hi ho)

private def Turn {G : Digraph V} (P : Wiring G) (a b c : V) : Prop :=
  ∃ (i : G.Adj a b) (o : G.Adj b c), (P b (notSource i) (notSink o) ⟨a, i⟩).val = c

private theorem turn_inc {G : Digraph V} {P : Wiring G} {a b c : V} (h : Turn P a b c) :
    G.Adj a b ∧ G.Adj b c := by
  obtain ⟨i, o, _⟩ := h
  exact ⟨i, o⟩

private theorem turn_right {G : Digraph V} (P : Wiring G) (a b : V) (i : G.Adj a b)
    (h : ¬Sink G b) : ∃! c, Turn P a b c := by
  let c := P b (notSource i) h ⟨a, i⟩
  exact ⟨c, ⟨i, c.property, rfl⟩, fun _ ⟨_, _, e⟩ ↦ e.symm⟩

private theorem turn_left {G : Digraph V} (P : Wiring G) (c b : V) (o : G.Adj b c)
    (h : ¬Source G b) : ∃! a, Turn P a b c := by
  let f := P b h (notSink o)
  let a := f.symm ⟨c, o⟩
  refine ⟨a, ⟨a.property, o, congrArg Subtype.val (f.apply_symm_apply ⟨c, o⟩)⟩, ?_⟩
  rintro x ⟨i, _, he⟩
  exact congrArg Subtype.val (f.injective ((Subtype.ext he).trans (f.apply_symm_apply ⟨c, o⟩).symm))

private def routedCover {G : Digraph V} [Fintype V] (N : Network G) (P : Wiring G) : Cover G where
  paths := StartPaths G (Turn P)
  valid := by
    rintro _ ⟨a, b, s, rfl, ha, i, hs⟩
    obtain ⟨hw, hz⟩ := half_valid (fun t ↦ (turn_inc t).2) hs
    exact ⟨by simp, .cons_cons i hw, by simpa, hz⟩
  partition := by
    intro a b i
    obtain ⟨l, hl, ul⟩ := half_unique (adj := fun c b ↦ G.Adj b c)
      (fun x ↦ (N.rank x).val) (turn_left P)
      (fun t ↦ ⟨(turn_inc t).1, notSource (turn_inc t).1, N.rising (turn_inc t).1⟩) b a i
    obtain ⟨r, hr, ur⟩ := half_unique (adj := G.Adj)
      (fun x ↦ Fintype.card V - (N.rank x).val) (turn_right P)
      (fun {u v w} t ↦ ⟨(turn_inc t).2, notSink (turn_inc t).2, by
        have h : (N.rank v).val < (N.rank w).val := N.rising (turn_inc t).2
        have := (N.rank w).isLt
        omega⟩) a b i
    refine ⟨(l.reverse, r), (contexts_iff turn_inc ..).2 ⟨by simpa using hl, i, hr⟩, ?_⟩
    rintro ⟨s, t⟩ h
    obtain ⟨hs, _, ht⟩ := (contexts_iff turn_inc ..).1 h
    exact Prod.ext (by simpa using congrArg List.reverse (ul s.reverse hs)) (ur t ht)

/-- Every admissible graph has a genuine edge-partition cover, even when it has no vertices. -/
theorem exists_cover {G : Digraph V} [Fintype V] (N : Network G) : Nonempty (Cover G) :=
  ⟨routedCover N (wiring N)⟩

/-- An edge of the simple digraph is identified by its ordered endpoints. -/
abbrev Edge (G : Digraph V) := {e : V × V // G.Adj e.1 e.2}

/-- The edge from `a` to `b` exists and survives the cut. -/
def Kept {G : Digraph V} (R : Finset (Edge G)) (a b : V) : Prop :=
  ∃ h : G.Adj a b, (⟨(a, b), h⟩ : Edge G) ∉ R

/-- A broken piece is a nonempty intact run of vertices, bounded on each side by a cut or a
trail endpoint. Cutting two consecutive edges retains their common vertex as a singleton. -/
def Fragment {G : Digraph V} (C : Cover G) (R : Finset (Edge G)) (s : List V) : Prop :=
  s ≠ [] ∧ s.IsChain (Kept R) ∧ ∃ p t, p ++ s ++ t ∈ C.paths ∧
    (∀ q a, p = q ++ [a] → ¬(a :: s).IsChain (Kept R)) ∧
    (∀ b u, t = b :: u → ¬(s ++ [b]).IsChain (Kept R))

private theorem enclose {G : Digraph V} {C : Cover G} {R : Finset (Edge G)}
    (p s t : List V) (hs : s ≠ []) (hc : s.IsChain (Kept R))
    (hw : p ++ s ++ t ∈ C.paths) : ∃ u, Fragment C R u ∧ s <:+: u := by
  classical
  by_cases hl : ∃ q a, p = q ++ [a] ∧ (a :: s).IsChain (Kept R)
  · obtain ⟨q, a, rfl, ha⟩ := hl
    obtain ⟨u, hu, hi⟩ := enclose q (a :: s) t (by simp) ha (by simpa using hw)
    exact ⟨u, hu, (show s <:+: a :: s from ⟨[a], [], by simp⟩).trans hi⟩
  by_cases hr : ∃ b q, t = b :: q ∧ (s ++ [b]).IsChain (Kept R)
  · obtain ⟨b, q, rfl, hb⟩ := hr
    obtain ⟨u, hu, hi⟩ := enclose p (s ++ [b]) q (by simp) hb (by simpa using hw)
    exact ⟨u, hu, (s.prefix_append [b]).isInfix.trans hi⟩
  exact ⟨s, ⟨hs, hc, p, t, hw, fun q a e h ↦ hl ⟨q, a, e, h⟩,
    fun b q e h ↦ hr ⟨b, q, e, h⟩⟩, List.infix_rfl⟩
termination_by p.length + t.length
decreasing_by all_goals simp_all +zetaDelta

/-- Every broken word in the first cover occurs contiguously in a broken word in the second. -/
def Refines {G : Digraph V} (R : Finset (Edge G)) (C D : Cover G) : Prop :=
  ∀ s, Fragment C R s → ∃ t, Fragment D R t ∧ s <:+: t

/-- Consistency is mutual containment, not equality of sets of pieces. -/
def Consistent {G : Digraph V} (R : Finset (Edge G)) (C D : Cover G) : Prop :=
  Refines R C D ∧ Refines R D C

/-- Pairwise consistency after cutting, over all actual covers. -/
def Sufficient {G : Digraph V} (R : Finset (Edge G)) : Prop := ∀ C D : Cover G, Consistent R C D

private theorem refines_trans {G : Digraph V} {R : Finset (Edge G)} {A B C : Cover G}
    (hab : Refines R A B) (hbc : Refines R B C) : Refines R A C := by
  intro s hs
  obtain ⟨t, ht, hst⟩ := hab s hs
  obtain ⟨u, hu, htu⟩ := hbc t ht
  exact ⟨u, hu, hst.trans htu⟩

/-- Proposition 1: it suffices to compare against one specified member of the cover family. -/
theorem sufficient_iff_from {G : Digraph V} (R : Finset (Edge G)) (C : Cover G) :
    Sufficient R ↔ ∀ D, Consistent R C D := by
  refine ⟨fun h ↦ h C, fun h A B ↦ ?_⟩
  exact ⟨refines_trans (h A).2 (h B).1, refines_trans (h B).2 (h A).1⟩

/-- Equation 3: at every vertex with at least two distinct neighbors on each side, cut all
incoming edges or all outgoing edges. -/
def BranchCut {G : Digraph V} (R : Finset (Edge G)) : Prop :=
  ∀ v, 1 < Nat.card (Pred G v) → 1 < Nat.card (Succ G v) →
    (∀ a (h : G.Adj a v), (⟨(a, v), h⟩ : Edge G) ∈ R) ∨
    (∀ b (h : G.Adj v b), (⟨(v, b), h⟩ : Edge G) ∈ R)

private theorem forced {G : Digraph V} [Fintype V] (N : Network G) {R : Finset (Edge G)}
    (h : BranchCut R) {a b c d : V} (i : Kept R a b) (o : Kept R b c) (od : G.Adj b d) :
    c = d := by
  classical
  obtain ⟨hi, ni⟩ := i
  obtain ⟨ho, no⟩ := o
  have bal := N.balance b (notSource hi) (notSink ho)
  have hc : Nat.card (Succ G b) ≤ 1 := by
    by_contra! two
    rcases h b (bal ▸ two) two with left | right
    · exact ni (left a hi)
    · exact no (right c ho)
  exact congrArg Subtype.val (Fintype.card_le_one_iff.mp (by
    simpa only [Nat.card_eq_fintype_card] using hc) (⟨c, ho⟩ : Succ G b) ⟨d, od⟩)

private theorem follow {G : Digraph V} [Fintype V] (N : Network G) {R : Finset (Edge G)}
    (h : BranchCut R) (D : Cover G) (a b : V) (s p t : List V)
    (hw : p ++ a :: b :: t ∈ D.paths) (hc : (a :: b :: s).IsChain (Kept R)) : s <+: t := by
  induction s generalizing a b p t with
  | nil => exact List.nil_prefix
  | cons c s ih =>
    obtain ⟨i, hc'⟩ := List.isChain_cons_cons.mp hc
    have o := (List.isChain_cons_cons.mp hc').1
    have hv := D.valid _ hw
    cases t with
    | nil => exact ((hv.2.2.2 b (by simp)) c o.choose).elim
    | cons d t =>
      have htail := hv.2.1.right_of_append
      have od := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp htail).2).1
      obtain rfl := forced N h i o od
      obtain ⟨q, eq⟩ := ih b c (p ++ [a]) t (by simpa using hw) hc'
      exact ⟨q, congrArg (c :: ·) eq⟩

private theorem singleton_in_cover {G : Digraph V} [Fintype V] (N : Network G)
    (R : Finset (Edge G)) (C : Cover G) (v : V) : ∃ s, Fragment C R s ∧ [v] <:+: s := by
  classical
  by_cases h : Source G v
  · obtain ⟨⟨w, i⟩⟩ := (Nat.card_eq_one_iff_unique.mp (N.atSource v h)).2
    obtain ⟨⟨p, t⟩, hw, _⟩ := C.partition v w i
    exact enclose p [v] (w :: t) (by simp) (.singleton v) (by simpa using hw)
  · obtain ⟨w, i⟩ : ∃ w, G.Adj w v := by simpa [Source] using h
    obtain ⟨⟨p, t⟩, hw, _⟩ := C.partition w v i
    exact enclose (p ++ [w]) [v] t (by simp) (.singleton v) (by simpa using hw)

private theorem refines_of_branchCut {G : Digraph V} [Fintype V] (N : Network G)
    {R : Finset (Edge G)} (h : BranchCut R) (C D : Cover G) : Refines R C D := by
  rintro (_ | ⟨a, _ | ⟨b, s⟩⟩) ⟨hn, hc, _⟩
  · exact (hn rfl).elim
  · exact singleton_in_cover N R D a
  · obtain ⟨⟨p, t⟩, hw, _⟩ := D.partition a b (List.isChain_cons_cons.mp hc).1.choose
    obtain ⟨q, e⟩ := follow N h D a b s p t hw hc
    exact enclose p (a :: b :: s) q (by simp) hc (by simpa [← e] using hw)

private noncomputable def override {G : Digraph V} (P : Wiring G) (v : V)
    (f : Pred G v ≃ Succ G v) : Wiring G := by
  classical
  intro u hi ho
  exact if h : u = v then h ▸ f else P u hi ho

private theorem override_apply {G : Digraph V} (P : Wiring G) (v : V) (f : Pred G v ≃ Succ G v)
    (hi : ¬Source G v) (ho : ¬Sink G v) : override P v f v hi ho = f := by
  classical
  simp [override]

private theorem realize_turn {G : Digraph V} [Fintype V] (N : Network G) (P : Wiring G)
    {a b c : V} (h : Turn P a b c) :
    ∃ p t : List V, p ++ a :: b :: c :: t ∈ (routedCover N P).paths := by
  let C := routedCover N P
  obtain ⟨⟨p, t⟩, hw, _⟩ := C.partition a b (turn_inc h).1
  obtain ⟨_, _, hh⟩ := (contexts_iff turn_inc ..).1 hw
  cases t with
  | nil => exact (notSink (turn_inc h).2 hh).elim
  | cons d ds =>
    have td : Turn P a b d := hh.1
    have he := (turn_right P a b (turn_inc h).1 (notSink (turn_inc h).2)).unique h td
    exact ⟨p, ds, he.symm ▸ hw⟩

private theorem turn_of_triple {G : Digraph V} [Fintype V] (N : Network G) (P : Wiring G)
    {a b c : V} {w : List V} (hw : w ∈ (routedCover N P).paths) (hi : [a, b, c] <:+: w) :
    Turn P a b c := by
  obtain ⟨p, t, rfl⟩ := hi
  have hh := (contexts_iff (T := Turn P) turn_inc p a b (c :: t)).1
  exact (hh (by simpa only [List.append_assoc, List.cons_append, List.nil_append,
    routedCover] using hw)).2.2.1

private theorem branchCut_of_sufficient {G : Digraph V} [Fintype V] (N : Network G)
    {R : Finset (Edge G)} (ok : Sufficient R) : BranchCut R := by
  classical
  intro v _ two
  by_contra! bad
  obtain ⟨⟨a, i, ni⟩, ⟨b, o, no⟩⟩ := bad
  let P := wiring N
  let f := P v (notSource i) (notSink o)
  let x : Pred G v := ⟨a, i⟩
  let y : Succ G v := ⟨b, o⟩
  obtain ⟨z, hz⟩ := Fintype.exists_ne_of_one_lt_card (by
    simpa only [Nat.card_eq_fintype_card] using two) y
  let g := f.trans (Equiv.swap (f x) y)
  let A := override P v g
  let B := override P v (g.trans (Equiv.swap y z))
  have hg : g x = y := Equiv.swap_apply_left ..
  have ta : Turn A a v b := ⟨i, o, by simpa only [A, override_apply] using congrArg Subtype.val hg⟩
  have tb : ¬Turn B a v b := by
    rintro ⟨_, _, e⟩
    apply hz
    apply Subtype.ext
    have h' : (g.trans (Equiv.swap y z)) x = z := by simp [hg]
    exact (congrArg Subtype.val h').symm.trans (by simpa only [B, override_apply] using e)
  obtain ⟨p, t, hw⟩ := realize_turn N A ta
  have chain : [a, v, b].IsChain (Kept R) := .cons_cons ⟨i, ni⟩ (.cons_cons ⟨o, no⟩ (.singleton b))
  obtain ⟨s, hs, htr⟩ := enclose (C := routedCover N A) p [a, v, b] t (by simp) chain
    (by simpa using hw)
  obtain ⟨u, ⟨_, _, q, r, hu, _⟩, hsu⟩ := (ok (routedCover N A) (routedCover N B)).1 s hs
  exact tb (turn_of_triple N B hu ((htr.trans hsu).trans ⟨q, r, rfl⟩))

/-- Proposition 4's feasible-family characterization: pairwise consistency of the cut covers
is equivalent to cutting an entire side of each branching vertex. -/
theorem sufficient_iff_branchCut {G : Digraph V} [Fintype V] (N : Network G) (R : Finset (Edge G)) :
    Sufficient R ↔ BranchCut R :=
  ⟨branchCut_of_sufficient N, fun h C D ↦
    ⟨refines_of_branchCut N h C D, refines_of_branchCut N h D C⟩⟩

/-- The combinatorial and semantic constraints select exactly the same cuts. -/
theorem feasible_families_eq {G : Digraph V} [Fintype V] (N : Network G) :
    {R : Finset (Edge G) | BranchCut R} = {R | Sufficient R} :=
  Set.ext fun R ↦ (sufficient_iff_branchCut N R).symm

/-- Equations 1 and 2 have a common attained optimum. Every optimizer of the local constraints
is sufficient and minimizes cardinality among all sufficient cuts. -/
theorem minimum_sufficient_cut {G : Digraph V} [Fintype V] (N : Network G) :
    (∃ R : Finset (Edge G), BranchCut R ∧ ∀ Q : Finset (Edge G), BranchCut Q → R.card ≤ Q.card) ∧
    ∀ R : Finset (Edge G),
      (BranchCut R ∧ ∀ Q : Finset (Edge G), BranchCut Q → R.card ≤ Q.card) ↔
      (Sufficient R ∧ ∀ Q : Finset (Edge G), Sufficient Q → R.card ≤ Q.card) := by
  classical
  let F := {R : Finset (Edge G) | BranchCut R}
  have all : BranchCut (Finset.univ : Finset (Edge G)) := fun _ _ _ ↦ .inl (by simp)
  have ex : ∃ n, ∃ R ∈ F, R.card = n := ⟨_, _, all, rfl⟩
  obtain ⟨r, hr, er⟩ := Nat.find_spec ex
  refine ⟨⟨r, hr, fun q hq ↦ er ▸ Nat.find_min' ex ⟨q, hq, rfl⟩⟩, ?_⟩
  change ∀ R, (R ∈ F ∧ ∀ Q ∈ F, _) ↔ (R ∈ {Q | Sufficient Q} ∧ ∀ Q ∈ {Q | Sufficient Q}, _)
  rw [show F = _ from feasible_families_eq N]
  intro R
  exact Iff.rfl

private theorem starting_edge {G : Digraph V} (C : Cover G) {a : V} {w : List V}
    (hw : w ∈ C.paths) (head : w.head? = some a) : ∃ b t, w = a :: b :: t ∧ G.Adj a b := by
  obtain ⟨len, chain, _⟩ := C.valid _ hw
  cases w with
  | nil => simp at head
  | cons x xs =>
    obtain rfl : x = a := by simpa using head
    cases xs with
    | nil => simp at len
    | cons b t => exact ⟨b, t, rfl, (List.isChain_cons_cons.mp chain).1⟩

/-- The words of an edge partition start exactly once at each source. Thus indexing by sources
counts actual trails, rather than counting all ways of ordering a cover. -/
theorem Cover.unique_start {G : Digraph V} [Fintype V] (N : Network G) (C : Cover G)
    {a : V} (ha : Source G a) : ∃! w, w ∈ C.paths ∧ w.head? = some a := by
  obtain ⟨⟨b, i⟩, only⟩ := Nat.card_eq_one_iff_exists.mp (N.atSource a ha)
  obtain ⟨⟨p, t⟩, hw, uniq⟩ := C.partition a b i
  cases p using List.reverseRecOn with
  | nil =>
    refine ⟨a :: b :: t, ⟨hw, rfl⟩, ?_⟩
    rintro w ⟨h, hh⟩
    obtain ⟨c, s, rfl, j⟩ := starting_edge C h hh
    obtain rfl : c = b := congrArg Subtype.val (only ⟨c, j⟩)
    have he := congrArg Prod.snd (uniq ([], s) h)
    rw [show s = t from he]
  | append_singleton p x =>
    have hw' : p ++ x :: a :: b :: t ∈ C.paths := by simpa using hw
    have h := (C.valid _ hw').2.1.right_of_append
    exact (ha x (List.isChain_cons_cons.mp h).1).elim

private theorem ending_edge {G : Digraph V} (C : Cover G) {b : V} {w : List V}
    (hw : w ∈ C.paths) (last : w.getLast? = some b) : ∃ a p, w = p ++ [a, b] ∧ G.Adj a b := by
  obtain ⟨p, rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨len, chain, _⟩ := C.valid _ hw
  cases p using List.reverseRecOn with
  | nil => simp at len
  | append_singleton p a =>
    have hc : (p ++ [a, b]).IsChain G.Adj := by simpa using chain
    exact ⟨a, p, by simp, List.isChain_pair.mp hc.right_of_append⟩

/-- Dually, every sink terminates exactly one word of any cover. -/
theorem Cover.unique_end {G : Digraph V} [Fintype V] (N : Network G) (C : Cover G)
    {b : V} (hb : Sink G b) : ∃! w, w ∈ C.paths ∧ w.getLast? = some b := by
  obtain ⟨⟨a, i⟩, only⟩ := Nat.card_eq_one_iff_exists.mp (N.atSink b hb)
  obtain ⟨⟨p, t⟩, hw, uniq⟩ := C.partition a b i
  cases t with
  | nil =>
    refine ⟨p ++ [a, b], ⟨hw, by simp⟩, ?_⟩
    rintro w ⟨h, hh⟩
    obtain ⟨c, s, rfl, j⟩ := ending_edge C h hh
    obtain rfl : c = a := congrArg Subtype.val (only ⟨c, j⟩)
    have he := congrArg Prod.fst (uniq (s, []) h)
    rw [show s = p from he]
  | cons c cs =>
    have hw' : p ++ a :: b :: c :: cs ∈ C.paths := hw
    have h := (C.valid _ hw').2.1.right_of_append
    exact (hb c (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp h).2).1).elim

end Cslib.Bioinformatics.Assembly.ContigBreaking

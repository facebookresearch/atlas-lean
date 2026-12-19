/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.SimpleGraph.GraphProducts.LexProduct
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fintype.Powerset
import Mathlib.SetTheory.Cardinal.Finite

/-!
# Distinguishing labelings of lexicographic products

The palette is labeled; graph automorphisms permute vertices, not colors. Distinguishing
labelings need not be proper. For the existing `SimpleGraph.lexProduct`, Sabidussi's criterion
determines when an automorphism must preserve the copies of the inner graph. In that case,
the coloring orbits on the whole product are themselves colorings on the base, up to its
automorphisms, with one palette entry per distinguishing orbit of the inner graph.

For a union of connected isomorphic components, distinct components must receive distinct
orbit entries. For a general base, the entries only need to distinguish the base; making
them all distinct can overestimate the number of colors needed.
-/

namespace SimpleGraph

variable {V W A : Type*} (G : SimpleGraph V) (H : SimpleGraph W)

/-- **Distinguishing vertex labeling.** A labeling is distinguishing if every graph automorphism
that preserves the label of every vertex fixes every vertex. Adjacent labels may agree.

Source: B. Ahmadi, F. Alinaghipour and M. H. Shekarriz, [*Number of Distinguishing Colorings and Partitions*, §1, p. 2](https://arxiv.org/pdf/1910.12102v2#page=2),
following Albertson and Collins. -/
@[expose] public def IsDistinguishing (c : V → A) : Prop :=
  ∀ e : G ≃g G, (∀ x, c (e x) = c x) → ∀ x, e x = x

/-- **Equivalence of distinguishing labelings.** Two distinguishing labelings with the same
palette are equivalent if a vertex automorphism carries each label to the same label.
There is no quotient by permutations of the palette.

Source: Ahmadi, Alinaghipour and Shekarriz, [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4). -/
@[expose] public def distinguishingSetoid (A : Type*) :
    Setoid {c : V → A // G.IsDistinguishing c} where
  r c d := ∃ e : G ≃g G, ∀ x, d.val (e x) = c.val x
  iseqv := ⟨fun _ => ⟨(Iso.refl : G ≃g G), fun _ => rfl⟩, by
    rintro _ _ ⟨e, h⟩; exact ⟨e.symm, fun x => (by simpa using (h (e.symm x)).symm)⟩, by
    rintro _ _ _ ⟨e, h⟩ ⟨f, g⟩; exact ⟨e.trans f, fun x => (g (e x)).trans (h x)⟩⟩

/-- **Orbit palette of distinguishing labelings.** One color stands for one equivalence
class of distinguishing labelings of the graph by the original palette. A palette of $k$
colors permits at most $k$ to be used, not necessarily all $k$.

Source: Ahmadi, Alinaghipour and Shekarriz, [§2, definition of $\Phi_k$, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4). -/
public abbrev DistinguishingOrbits (A : Type*) := Quotient (G.distinguishingSetoid A)

private lemma lex_adj (p q : V × W) : (G.lexProduct H).Adj p q ↔
    G.Adj p.1 q.1 ∨ p.1 = q.1 ∧ H.Adj p.2 q.2 := by
  rw [lexProduct, fromRel_adj]; constructor
  · rintro ⟨_, h | h⟩
    · exact h
    · rcases h with h | ⟨e, h⟩; exacts [.inl h.symm, .inr ⟨e.symm, h.symm⟩]
  · intro h; refine ⟨?_, .inl h⟩; rintro rfl; simp at h

private def assembled (e : G ≃g G) (f : V → H ≃g H) : G.lexProduct H ≃g G.lexProduct H where
  toEquiv := Equiv.prodShear e.toEquiv (fun x => (f x).toEquiv)
  map_rel_iff' := by
    rintro ⟨x, y⟩ ⟨z, w⟩; rw [lex_adj, lex_adj]; change
      G.Adj (e x) (e z) ∨ e x = e z ∧ H.Adj (f x y) (f z w) ↔ _
    rw [e.map_adj_iff, e.injective.eq_iff]; by_cases h : x = z
    · subst z; simp [(f x).map_adj_iff]
    · simp [h]

/-- **Fiber partition preserved by every product automorphism.** Two vertices of $G[H]$
belong to the same copy of $H$ precisely when their first coordinates agree. Naturality
requires every graph automorphism to preserve and reflect this relation.

Source: Ahmadi, Alinaghipour and Shekarriz, [§5, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13),
using Hemminger's terminology for natural isomorphisms. -/
@[expose] public def HasNaturalLexAut : Prop := ∀ e : G.lexProduct H ≃g G.lexProduct H,
  ∀ p q, (e p).1 = (e q).1 ↔ p.1 = q.1

private lemma split_aut [Nonempty W] (nat : G.HasNaturalLexAut H)
    (g : G.lexProduct H ≃g G.lexProduct H) : ∃ (e : G ≃g G) (f : V → H ≃g H),
      ∀ x y, g (x, y) = (e x, f x y) := by
  classical
  let a := Classical.arbitrary W
  let e : V ≃ V := {
    toFun x := (g (x, a)).1
    invFun z := (g.symm (z, a)).1
    left_inv x := by
      have h := (nat g.symm ((g (x, a)).1, a) (g (x, a))).mpr rfl
      simpa using h
    right_inv z := by
      have h := (nat g ((g.symm (z, a)).1, a) (g.symm (z, a))).mpr rfl
      simpa using h }
  have fst (x : V) (y : W) : (g (x, y)).1 = e x := (nat g _ _).mpr rfl
  have inv (x : V) (y : W) : (g.symm (e x, y)).1 = x := by
    have h := (nat g.symm (e x, y) (g (x, a))).mpr rfl; simpa using h
  let base : G ≃g G := {
    toEquiv := e
    map_rel_iff' := by
      intro x z; by_cases h : x = z
      · subst z; simp
      · simpa [lex_adj, fst, h] using (g.map_adj_iff (v := (x, a)) (w := (z, a))) }
  let f (x : V) : H ≃g H := {
    toFun y := (g (x, y)).2
    invFun w := (g.symm (e x, w)).2
    left_inv y := by
      have h : (e x, (g (x, y)).2) = g (x, y) := Prod.ext (fst x y).symm rfl
      simp [h]
    right_inv w := by
      have h : (x, (g.symm (e x, w)).2) = g.symm (e x, w) := Prod.ext (inv x w).symm rfl
      simp [h]
    map_rel_iff' := by
      intro y w; simpa [lex_adj, fst] using (g.map_adj_iff (v := (x, y)) (w := (x, w))) }
  exact ⟨base, f, fun x y => Prod.ext (fst x y) rfl⟩

private abbrev slice (c : V × W → A) (x : V) := fun y => c (x, y)

private def profile (c : V × W → A) (h : ∀ x, H.IsDistinguishing (slice c x)) (x : V) :
    H.DistinguishingOrbits A := Quotient.mk _ ⟨_, h x⟩

private lemma necessary [Nonempty W] {c : V × W → A} (hc : (G.lexProduct H).IsDistinguishing c) :
    ∃ h : ∀ x, H.IsDistinguishing (slice c x), G.IsDistinguishing (profile H c h) := by
  classical
  have inside (x : V) : H.IsDistinguishing (slice c x) := by
    intro b hb y
    let f (i : V) := if i = x then b else (Iso.refl : H ≃g H)
    have ok (p : V × W) : c (assembled G H ((Iso.refl : G ≃g G)) f p) = c p := by
      rcases p with ⟨i, w⟩; change c (i, f i w) = _
      by_cases eq : i = x
      · subst i; simpa [f, slice] using hb w
      · simp [f, eq]
    have eq := congrArg Prod.snd (hc _ ok (x, y)); simpa [assembled, f] using eq
  refine ⟨inside, ?_⟩; intro e he
  have matchColors (x : V) : ∃ b : H ≃g H, ∀ y, c (e x, b y) = c (x, y) :=
    Quotient.exact (he x).symm
  choose f hf using matchColors
  intro x
  exact congrArg Prod.fst (hc (assembled G H e f) (fun p => hf p.1 p.2) (x, Classical.arbitrary W))

private lemma sufficient [Nonempty W] (nat : G.HasNaturalLexAut H) {c : V × W → A}
    (h : ∀ x, H.IsDistinguishing (slice c x)) (base : G.IsDistinguishing (profile H c h)) :
    (G.lexProduct H).IsDistinguishing c := by
  intro g ok p; obtain ⟨e, f, form⟩ := split_aut G H nat g
  have aligned (x : V) (y : W) : c (e x, f x y) = c (x, y) := form x y ▸ ok (x, y)
  have fixed (x : V) := base e (fun z => (Quotient.sound (s := H.distinguishingSetoid A)
    (a := ⟨_, h z⟩) (b := ⟨_, h (e z)⟩) ⟨f z, aligned z⟩).symm) x
  rcases p with ⟨x, y⟩; rw [form, fixed]
  exact Prod.ext rfl (h x (f x) (by simpa [fixed, slice] using aligned x) y)

/-- **Distinguishing criterion for an individual product labeling.** Suppose the fibers are
nonempty and every automorphism maps fibers to fibers. A labeling of $G[H]$ is distinguishing
precisely when each fiber labeling distinguishes $H$ and the resulting labeling of $G$ by fiber
orbits distinguishes $G$. Distinct fibers need not all receive different patterns: every
nonidentity automorphism of the base must change at least one pattern.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4): the orbit labels
  must distinguish the base, so each nonidentity base automorphism must change some pattern.
  [Cor. 2.4, p. 6](https://arxiv.org/pdf/math/0601414v1#page=6) specializes the resulting
  numerical test to a symmetric inner action.
- Ahmadi, Alinaghipour and Shekarriz,
  [Thm. 5.1, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13), state the graph minimum-palette
  formula. The proof asks for inequivalent patterns at every pair of vertices related by a
  nonidentity automorphism. This is stronger than needed: with singleton fibers, cyclic labels
  $(0,0,1,2)$ distinguish $C_4$, since the two uniquely labeled adjacent vertices must be fixed.
  A rotation still maps one vertex labeled $0$ to the other. -/
public theorem isDistinguishing_lexProduct_iff [Nonempty W] (nat : G.HasNaturalLexAut H)
    (c : V × W → A) : (G.lexProduct H).IsDistinguishing c ↔
    ∃ h : ∀ x, H.IsDistinguishing (fun y => c (x, y)),
      G.IsDistinguishing (fun x => Quotient.mk (H.distinguishingSetoid A) ⟨_, h x⟩) :=
  ⟨necessary G H, fun ⟨h, b⟩ => sufficient G H nat h b⟩

private abbrev lab (X : SimpleGraph V) (C : Type*) := {c : V → C // X.IsDistinguishing c}

private noncomputable def compress [Nonempty W] (c : lab (G.lexProduct H) A) :
    lab G (H.DistinguishingOrbits A) :=
  ⟨profile H c.val (necessary G H c.prop).choose, (necessary G H c.prop).choose_spec⟩

private lemma compress_rel [Nonempty W] (nat : G.HasNaturalLexAut H)
    (c d : lab (G.lexProduct H) A) :
    ((G.lexProduct H).distinguishingSetoid A).r c d ↔
      (G.distinguishingSetoid (H.DistinguishingOrbits A)).r (compress G H c) (compress G H d) := by
  constructor
  · rintro ⟨g, hg⟩; obtain ⟨e, f, form⟩ := split_aut G H nat g
    refine ⟨e, ?_⟩; intro x; symm; apply Quotient.sound (s := H.distinguishingSetoid A)
    refine ⟨f x, fun y => ?_⟩
    change d.val (e x, f x y) = c.val (x, y); rw [← form]; exact hg _
  · rintro ⟨e, he⟩
    have matchAt (x : V) : ∃ b : H ≃g H, ∀ y, d.val (e x, b y) = c.val (x, y) :=
      Quotient.exact (he x).symm
    choose f hf using matchAt; exact ⟨assembled G H e f, fun p => hf p.1 p.2⟩

private lemma compress_surj [Nonempty W] (nat : G.HasNaturalLexAut H) :
    Function.Surjective (compress G H (A := A)) := by
  intro p
  let c (v : V × W) := (p.val v.1).out.val v.2
  have inside (x : V) : H.IsDistinguishing (slice c x) := (p.val x).out.prop
  have eq (x : V) : profile H c inside x = p.val x := by
    exact Quotient.out_eq (p.val x)
  have hc := sufficient G H nat inside (by simpa only [funext eq] using p.prop)
  exact ⟨⟨c, hc⟩, Subtype.ext (funext eq)⟩

/-- **Composition of distinguishing-coloring orbits for a lexicographic product.** Suppose the
fibers are nonempty and every automorphism maps fibers to fibers. The equivalence classes of
distinguishing $A$-labelings of $G[H]$ are in bijection with the equivalence classes of
distinguishing labelings of $G$ whose palette consists of the distinguishing $A$-labeling
orbits of $H$. The bijection records one such orbit per base vertex.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4), uses the fiber
  orbits as a palette; [Cor. 2.4, p. 6](https://arxiv.org/pdf/math/0601414v1#page=6) gives the
  symmetric-inner-action case. The bijection between the two quotient sets is deduced here by
  recording one orbit at each base vertex and lifting equivalent patterns fiber by fiber.
- Ahmadi, Alinaghipour and Shekarriz, [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4),
  define the orbit counts; [Thm. 5.1, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13) gives
  the finite graph minimum. -/
public noncomputable def distinguishingOrbitsLexEquiv [Nonempty W] (nat : G.HasNaturalLexAut H)
    (A : Type*) :
    (G.lexProduct H).DistinguishingOrbits A ≃
      G.DistinguishingOrbits (H.DistinguishingOrbits A) := by
  let F (c : lab (G.lexProduct H) A) :=
    Quotient.mk (G.distinguishingSetoid (H.DistinguishingOrbits A)) (compress G H c)
  have ker (c d : lab (G.lexProduct H) A) :
      ((G.lexProduct H).distinguishingSetoid A).r c d ↔ F c = F d :=
    (compress_rel G H nat c d).trans Quotient.eq.symm
  have onto : Function.Surjective F := Quotient.mk_surjective.comp (compress_surj G H nat)
  exact (Quotient.congrRight ker).trans (Setoid.quotientKerEquivOfSurjective F onto)

private lemma emb_label {B : Type*} (f : A ↪ B) {c : V → A} (h : G.IsDistinguishing c) :
    G.IsDistinguishing (f ∘ c) := fun e he => h e (fun x => f.injective (he x))

private lemma has_palette [Finite V] : ∃ k : ℕ, ∃ c : V → Fin k, G.IsDistinguishing c := by
  classical
  let := Fintype.ofFinite V
  exact ⟨_, Fintype.equivFin V, fun _ h x => (Fintype.equivFin V).injective (h x)⟩

/-- **Distinguishing number.** The least size of a palette admitting a vertex labeling
preserved only by the identity automorphism. Unused colors are allowed. The empty graph
on no vertices has distinguishing number zero under this convention.

Source: Ahmadi, Alinaghipour and Shekarriz, [§1, p. 2](https://arxiv.org/pdf/1910.12102v2#page=2),
following Albertson and Collins, with the empty palette allowed here. -/
public noncomputable def distinguishingNumber [Finite V] : ℕ := by
  classical exact Nat.find (has_palette G)

private lemma palette_iff [Finite V] [Finite A] :
    Nonempty (lab G A) ↔ G.distinguishingNumber ≤ Nat.card A := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_eq_fintype_card]; constructor
  · rintro ⟨c⟩
    exact Nat.find_min' (has_palette G) ⟨_, emb_label G (Fintype.equivFin A).toEmbedding c.prop⟩
  · intro h; obtain ⟨c, hc⟩ := Nat.find_spec (has_palette G)
    have le : Fintype.card (Fin G.distinguishingNumber) ≤ Fintype.card A := by simpa using h
    obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le le
    exact ⟨⟨_, emb_label G f hc⟩⟩

/-- **Minimum-palette formula for natural lexicographic products.** A $k$-color palette
can distinguish the finite product $G[H]$ exactly when the number of inequivalent
distinguishing $k$-labelings of $H$ is at least the distinguishing number of $G$. Thus
the distinguishing number of the product is the least such $k$. The inner graph must be
nonempty, and all product automorphisms must preserve its fibers.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4), gives the finite
  minimum from the number of distinguishing inner labelings and the order of the inner group;
  [Cor. 2.4, p. 6](https://arxiv.org/pdf/math/0601414v1#page=6) gives the binomial form for a
  symmetric inner action.
- Ahmadi, Alinaghipour and Shekarriz,
  [Thm. 5.1, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13), state the graph formula in terms
  of their orbit count from [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4). Alikhani and
  Soltani, [Thms. 2.1–2.2, pp. 3–4](https://arxiv.org/pdf/1606.08184v1#page=3), give earlier
  bounds for connected factors, not the exact orbit formula. -/
public theorem distinguishingNumber_lexProduct_le_iff [Finite V] [Finite W] [Nonempty W]
    (nat : G.HasNaturalLexAut H) (k : ℕ) : (G.lexProduct H).distinguishingNumber ≤ k ↔
      G.distinguishingNumber ≤ Nat.card (H.DistinguishingOrbits (Fin k)) := by
  classical
  let : Finite (H.DistinguishingOrbits (Fin k)) := Quotient.finite _
  rw [← palette_iff G]; have h := palette_iff (G.lexProduct H) (A := Fin k)
  rw [Nat.card_fin] at h; rw [← h]; constructor
  · rintro ⟨c⟩; exact ⟨compress G H c⟩
  · rintro ⟨d⟩; obtain ⟨c, _⟩ := compress_surj G H nat d; exact ⟨c⟩

private lemma compl_lex (p q : V × W) : (Gᶜ.lexProduct Hᶜ).Adj p q ↔
    p ≠ q ∧ ¬ (G.lexProduct H).Adj p q := by
  obtain ⟨x, y⟩ := p; obtain ⟨z, w⟩ := q
  simp only [lex_adj, compl_adj]; by_cases h : x = z
  · subst z; simp
  · simp [h]

private def dualAut (f : G.lexProduct H ≃g G.lexProduct H) :
    Gᶜ.lexProduct Hᶜ ≃g Gᶜ.lexProduct Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by intro p q; change (_ : SimpleGraph _).Adj (f p) (f q) ↔ _
                     simp only [compl_lex, f.injective.ne_iff, f.map_adj_iff]

private lemma dual_natural (nat : G.HasNaturalLexAut H) : Gᶜ.HasNaturalLexAut Hᶜ := by
  intro e p q
  have h : Gᶜᶜ.HasNaturalLexAut Hᶜᶜ := by simpa using nat
  exact h (dualAut _ _ e) p q

-- An entire target fiber cannot lie in the image of one source fiber which is split
-- between two target fibers. This is the only part that needs the fibers finite.
private lemma outside_fiber [Finite W] (g : G.lexProduct H ≃g G.lexProduct H) {x : V} {y w : W}
    (mix : (g (x, y)).1 ≠ (g (x, w)).1) (u : V) : ∃ z : W, (g.symm (u, z)).1 ≠ x := by
  classical
  by_contra! same
  let f (z : W) := (g.symm (u, z)).2
  have inj : Function.Injective f := by
    intro a b hab
    have eq := g.symm.injective (Prod.ext ((same a).trans (same b).symm) hab)
    exact congrArg Prod.snd eq
  have all (v : W) : (g (x, v)).1 = u := by
    obtain ⟨z, h⟩ := Finite.surjective_of_injective inj v
    have eq : g.symm (u, z) = (x, v) := Prod.ext (same z) h
    rw [← eq]; simp
  exact mix ((all y).trans (all w).symm)

private lemma outside_adj (g : G.lexProduct H ≃g G.lexProduct H) {r p q : V × W}
    (outside : (g.symm r).1 ≠ p.1) (same : p.1 = q.1) :
    (G.lexProduct H).Adj r (g p) ↔ (G.lexProduct H).Adj r (g q) := by
  have eq : (g.symm r).1 ≠ q.1 := same ▸ outside
  simpa only [RelIso.apply_symm_apply] using (show
    (G.lexProduct H).Adj (g (g.symm r)) (g p) ↔ (G.lexProduct H).Adj (g (g.symm r)) (g q) by
      simp only [g.map_adj_iff, lex_adj, eq, false_and, or_false, same])

-- Nonadjacent images of vertices from one source fiber force both false twins
-- downstairs and a nontrivial separation in the inner graph.
private lemma split_nonedge [Finite W] (g : G.lexProduct H ≃g G.lexProduct H) (x : V) (y w : W)
    (mix : (g (x, y)).1 ≠ (g (x, w)).1) (nonedge : ¬G.Adj (g (x, y)).1 (g (x, w)).1) :
    ¬Function.Injective G.neighborSet ∧ ¬H.Preconnected := by
  let a := g (x, y); let b := g (x, w)
  have outside := outside_fiber G H g mix
  constructor
  · intro inj; apply mix; apply inj; ext u
    change G.Adj a.1 u ↔ G.Adj b.1 u
    by_cases eq : u = a.1
    · subst u; simp [show ¬G.Adj b.1 a.1 from fun h => nonedge h.symm]
    by_cases eq' : u = b.1
    · subst u; simp [show ¬G.Adj a.1 b.1 from nonedge]
    obtain ⟨z, hz⟩ := outside u
    have h := outside_adj G H g (p := (x, y)) (q := (x, w)) hz rfl
    change (G.lexProduct H).Adj (u, z) a ↔ (G.lexProduct H).Adj (u, z) b at h
    rw [G.adj_comm a.1 u, G.adj_comm b.1 u]; simpa [lex_adj, eq, eq'] using h
  · intro conn
    let inside (z : W) := (g.symm (a.1, z)).1 = x
    have start : inside a.2 := by change (g.symm a).1 = x; simp [a]
    obtain ⟨z, hz⟩ := outside a.1
    apply hz; clear hz
    have path := (H.reachable_iff_reflTransGen _ _).mp (conn a.2 z)
    induction path with
    | refl => exact start
    | @tail v w' _ edge ih =>
      by_contra away
      have same : (g.symm (a.1, v)).1 = (x, w).1 := ih
      have h := outside_adj G H g (p := g.symm (a.1, v)) (q := (x, w))
        (r := (a.1, w')) (same ▸ away) same
      have adj : (G.lexProduct H).Adj (a.1, w') (g (g.symm (a.1, v))) := by
        rw [RelIso.apply_symm_apply, lex_adj]; exact .inr ⟨rfl, edge.symm⟩
      have endAdj := (lex_adj G H _ _).mp (h.mp adj)
      exact endAdj.elim nonedge (fun e => mix e.1)

private lemma unsplit [Finite W] (ho : ¬H.Preconnected → Function.Injective G.neighborSet)
    (hc : ¬Hᶜ.Preconnected → Function.Injective Gᶜ.neighborSet)
    (g : G.lexProduct H ≃g G.lexProduct H)
    (x : V) (y w : W) : (g (x, y)).1 = (g (x, w)).1 := by
  by_contra mix
  by_cases adj : G.Adj (g (x, y)).1 (g (x, w)).1
  · have h := split_nonedge _ _ (dualAut G H g) x y w mix (fun a => a.2 adj)
    exact h.1 (hc h.2)
  · have h := split_nonedge G H g x y w mix adj; exact h.1 (ho h.2)

-- Exchange a whole connected component of the fiber between a pair of false twins.
private lemma necessary_twins (nat : G.HasNaturalLexAut H) (dis : ¬H.Preconnected) :
    Function.Injective G.neighborSet := by
  classical
  intro a b twins; by_contra ne
  obtain ⟨u, v, diff⟩ : ∃ u v, ¬H.Reachable u v := by
    simpa only [Preconnected, not_forall] using dis
  let sw := Equiv.swap a b
  have row (x z : V) : G.Adj (sw x) z ↔ G.Adj x z := by
    have atTwins : G.Adj a z ↔ G.Adj b z := Set.ext_iff.mp twins z
    by_cases ha : x = a <;> by_cases hb : x = b <;> simp_all [sw, Equiv.swap_apply_def]
  let fiber (y : W) : V ≃ V := if H.Reachable u y then sw else Equiv.refl _
  have row' (y : W) (x z : V) : G.Adj (fiber y x) z ↔ G.Adj x z := by
    by_cases h : H.Reachable u y <;> simp [fiber, h, row]
  let perm : V × W ≃ V × W := {
    toFun p := (fiber p.2 p.1, p.2)
    invFun p := ((fiber p.2).symm p.1, p.2)
    left_inv := by intro p; simp
    right_inv := by intro p; simp }
  let g : G.lexProduct H ≃g G.lexProduct H := {
    toEquiv := perm
    map_rel_iff' := by
      rintro ⟨x, y⟩ ⟨z, w⟩; rw [lex_adj, lex_adj]; change
        G.Adj (fiber y x) (fiber w z) ∨ fiber y x = fiber w z ∧ H.Adj y w ↔ _
      rw [row', G.adj_comm x (fiber w z), row', G.adj_comm z x]
      by_cases e : H.Adj y w
      · have r : H.Reachable u y ↔ H.Reachable u w :=
          ⟨fun h => h.trans e.reachable, fun h => h.trans e.symm.reachable⟩
        have eq : fiber y = fiber w := by simp only [fiber, propext r]
        simp [eq, e]
      · simp [e] }
  have bad := (nat g (a, u) (a, v)).mpr rfl
  change fiber u a = fiber v a at bad; simp [fiber, sw, diff, Ne.symm ne] at bad

/-- **Sabidussi's naturality criterion for finite lexicographic fibers.** Every automorphism
of $G[H]$ preserves the fiber partition if and only if disconnectedness of $H$ rules out
equal open neighborhoods of distinct vertices of $G$, and disconnectedness of the complement
of $H$ rules them out in the complement of $G$. Here disconnectedness means that some two
vertices cannot reach each other; the statement also covers empty and singleton fibers.
Only the inner vertex set is required to be finite.

Sources:
- Sabidussi, *The composition of graphs* (1959) and *The lexicographic product of graphs* (1961),
  via Alikhani and Soltani,
  [Def. 1.1 and Thm. 1.2, p. 2](https://arxiv.org/pdf/1606.08184v1#page=2) (open and closed
  neighborhoods), and [Chan, p. 4](https://arxiv.org/pdf/math/0601414v1#page=4). Equal closed
  neighborhoods in the base are equal open neighborhoods in its complement.
- Árnadóttir, van Dobben de Bruyn, Kar, Roberson and Zeman,
  [p. 2](https://arxiv.org/pdf/2402.12344v2#page=2) and
  [Lemma 4.1 and Thm. 4.2, pp. 12–13](https://arxiv.org/pdf/2402.12344v2#page=12), attribute the
  criterion to both papers and prove the classical finite-graph case, including the obstruction
  from exchanging components. -/
public theorem hasNaturalLexAut_iff [Finite W] : G.HasNaturalLexAut H ↔
    (¬H.Preconnected → Function.Injective G.neighborSet) ∧
    (¬Hᶜ.Preconnected → Function.Injective Gᶜ.neighborSet) := by
  constructor
  · intro nat; exact ⟨necessary_twins G H nat, necessary_twins _ _ (dual_natural G H nat)⟩
  · rintro ⟨ho, hc⟩ e ⟨x, y⟩ ⟨z, w⟩; constructor
    · intro eq
      have h := unsplit G H ho hc e.symm (e (x, y)).1 (e (x, y)).2 (e (z, w)).2
      have right : ((e (x, y)).1, (e (z, w)).2) = e (z, w) := Prod.ext eq rfl
      rw [right] at h; simpa using h
    · intro eq; change x = z at eq; subst z; exact unsplit G H ho hc e x y w

private lemma automorphism_coords [Nonempty W] (nat : G.HasNaturalLexAut H) :
    Function.Bijective (fun t : (G ≃g G) × (V → H ≃g H) => assembled G H t.1 t.2) := by
  constructor
  · rintro ⟨a, f⟩ ⟨b, g⟩ h; apply Prod.ext
    · apply RelIso.ext; intro x
      exact congrArg (fun e : G.lexProduct H ≃g G.lexProduct H =>
        (e (x, Classical.arbitrary W)).1) h
    · funext x; apply RelIso.ext; intro y
      exact congrArg (fun e : G.lexProduct H ≃g G.lexProduct H => (e (x, y)).2) h
  · intro g; obtain ⟨e, f, h⟩ := split_aut G H nat g
    exact ⟨(e, f), RelIso.ext (fun p => (h p.1 p.2).symm)⟩

/-- **Automorphism count for a fiber-preserving lexicographic product.** In a finite product
with nonempty inner graph and natural automorphisms, the automorphism count is the base
automorphism count times the inner automorphism count to the power of the number of base
vertices. Each choice gives a distinct automorphism.

Sources:
- Sabidussi (1959, 1961), via Árnadóttir et al.,
  [Lemma 4.1 and Thm. 4.2, pp. 12–13](https://arxiv.org/pdf/2402.12344v2#page=12), for the
  classical natural subgroup. Its coordinate description yields the finite count. Alikhani and
  Soltani, [Def. 1.1 and Thm. 1.2, p. 2](https://arxiv.org/pdf/1606.08184v1#page=2), and
  [Chan, p. 4](https://arxiv.org/pdf/math/0601414v1#page=4), identify the connection with the
  1959 criterion. -/
public theorem card_aut_lexProduct [Finite V] [Nonempty W] (nat : G.HasNaturalLexAut H) :
    Nat.card (G.lexProduct H ≃g G.lexProduct H) =
      Nat.card (G ≃g G) * Nat.card (H ≃g H) ^ Nat.card V := by
  rw [← Nat.card_congr (Equiv.ofBijective _ (automorphism_coords G H nat)),
    Nat.card_prod, Nat.card_fun]

private lemma orbit_size {c d : lab G A} (e f : G ≃g G)
    (he : ∀ x, c.val (e x) = d.val x) (hf : ∀ x, c.val (f x) = d.val x) : e = f := by
  apply RelIso.ext; intro x
  have h := d.prop (e.trans f.symm) (fun z => by
    change d.val (f.symm (e z)) = d.val z; have step := (hf (f.symm (e z))).symm
    rw [RelIso.apply_symm_apply] at step; exact step.trans (he z)) x
  simpa using congrArg f h

/-- **Labeled and inequivalent distinguishing colorings.** For a finite graph and a finite
palette, the number of distinguishing vertex labelings is the number of their orbits multiplied
by the graph automorphism count. Fixed labels, not just unlabeled color partitions, are
counted on the left.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4), counts the free
  orbits explicitly in the proof: the stabilizer of a distinguishing coloring is trivial.
  [Cor. 2.4, p. 6](https://arxiv.org/pdf/math/0601414v1#page=6) applies this count to the
  symmetric inner action.
- Ahmadi, Alinaghipour and Shekarriz, [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4), for
  equivalence under vertex automorphisms with fixed color names. -/
public theorem card_distinguishing_eq :
    Nat.card {c : V → A // G.IsDistinguishing c} =
      Nat.card (G.DistinguishingOrbits A) * Nat.card (G ≃g G) := by
  classical
  let F (p : G.DistinguishingOrbits A × (G ≃g G)) : lab G A :=
    ⟨fun x => p.1.out.val (p.2 x), by
      intro g h x
      let b := (p.2.symm.trans g).trans p.2
      have fixes (y : V) : p.1.out.val (b y) = p.1.out.val y := by simpa [b] using h (p.2.symm y)
      have eq := p.1.out.prop b fixes (p.2 x); apply p.2.injective; simpa [b] using eq⟩
  have orbit (p : G.DistinguishingOrbits A × (G ≃g G)) :
      Quotient.mk (G.distinguishingSetoid A) (F p) = p.1 := by
    calc Quotient.mk _ (F p) = Quotient.mk _ p.1.out :=
           Quotient.sound (s := G.distinguishingSetoid A) ⟨p.2, fun _ => rfl⟩
         _ = _ := Quotient.out_eq _
  have bij : Function.Bijective F := by
    constructor
    · rintro ⟨c, e⟩ ⟨d, f⟩ eq; have same : c = d := (orbit (c, e)).symm.trans (eq ▸ orbit (d, f))
      subst d; congr 1; apply orbit_size G (c := c.out) (d := F (c, e)) e f (fun _ => rfl)
      exact fun x => congrArg (fun h : lab G A => h.val x) eq.symm
    · intro c; let q := Quotient.mk (G.distinguishingSetoid A) c
      obtain ⟨e, he⟩ := Quotient.exact
        (show Quotient.mk _ c = Quotient.mk _ q.out from (Quotient.out_eq q).symm)
      exact ⟨(q, e), Subtype.ext (funext he)⟩
  rw [← Nat.card_congr (Equiv.ofBijective F bij), Nat.card_prod]

private def allPerms := ∀ (e : Equiv.Perm V) (x y : V), G.Adj (e x) (e y) ↔ G.Adj x y

private lemma unrestricted_iff (all : allPerms G) {c : V → A} :
    G.IsDistinguishing c ↔ Function.Injective c := by
  classical
  refine ⟨?_, fun h _ keep x => h (keep x)⟩
  intro h x y same
  let swap := Equiv.swap x y
  let e : G ≃g G := ⟨swap, all swap _ _⟩
  have keep (v : V) : c (e v) = c v := by
    change c (swap v) = _
    by_cases a : v = x <;> by_cases b : v = y <;> simp_all [swap, Equiv.swap_apply_def]
  have eq := h e keep x; simpa [e, swap] using eq.symm

private lemma all_number [Finite V] (all : allPerms G) : G.distinguishingNumber = Nat.card V := by
  classical
  let := Fintype.ofFinite V
  apply Nat.le_antisymm
  · rw [← palette_iff]; exact ⟨⟨id, (unrestricted_iff G all).mpr Function.injective_id⟩⟩
  · obtain ⟨c⟩ := (palette_iff G (A := Fin G.distinguishingNumber)).mpr (by rw [Nat.card_fin])
    have hc := Nat.card_le_card_of_injective c.val ((unrestricted_iff G all).mp c.prop)
    rwa [Nat.card_fin] at hc

private noncomputable def rangeEquiv [Finite V] (all : allPerms G) (A : Type*) :
    G.DistinguishingOrbits A ≃ {s : Finset A // s.card = Nat.card V} := by
  classical
  letI := Fintype.ofFinite V
  let S (c : lab G A) := Finset.univ.image c.val
  have mem (c : lab G A) (a : A) : a ∈ S c ↔ a ∈ Set.range c.val := by simp [S]
  have card (c : lab G A) : (S c).card = Nat.card V := by
    rw [Finset.card_image_of_injective _ ((unrestricted_iff G all).mp c.prop),
      Finset.card_univ, Nat.card_eq_fintype_card]
  have rel (c d : lab G A) : (G.distinguishingSetoid A).r c d ↔ S c = S d := by
    constructor
    · rintro ⟨e, h⟩; ext a; rw [mem, mem]; constructor
      · rintro ⟨x, rfl⟩; exact ⟨e x, h x⟩
      · rintro ⟨x, rfl⟩; exact ⟨e.symm x, by simpa using (h (e.symm x)).symm⟩
    · intro eq
      have same : Set.range c.val = Set.range d.val := by ext a; rw [← mem, ← mem, eq]
      let ce := Equiv.ofInjective c.val ((unrestricted_iff G all).mp c.prop)
      let de := Equiv.ofInjective d.val ((unrestricted_iff G all).mp d.prop)
      let e := (ce.trans (Equiv.subtypeEquivRight (fun a => Set.ext_iff.mp same a))).trans de.symm
      exact ⟨⟨e, all e _ _⟩, fun x =>
        Equiv.apply_ofInjective_symm ((unrestricted_iff G all).mp d.prop) _⟩
  let F (c : lab G A) : {s : Finset A // s.card = Nat.card V} := ⟨S c, card c⟩
  have ker (c d : lab G A) : (G.distinguishingSetoid A).r c d ↔ F c = F d :=
    (rel c d).trans ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
  refine (Quotient.congrRight ker).trans (Setoid.quotientKerEquivOfSurjective F ?_)
  · rintro ⟨s, sz⟩
    let e : V ≃ s := Fintype.equivOfCardEq (by simpa [Nat.card_eq_fintype_card] using sz.symm)
    let c : lab G A := ⟨fun x => (e x).val,
      (unrestricted_iff G all).mpr (Subtype.val_injective.comp e.injective)⟩
    refine ⟨c, Subtype.ext ?_⟩; change S c = s; ext a; rw [mem]; constructor
    · rintro ⟨x, rfl⟩; exact (e x).prop
    · intro ha; exact ⟨e.symm ⟨a, ha⟩, by simp [c]⟩

private lemma all_count [Finite V] [Finite A] (all : allPerms G) :
    Nat.card (G.DistinguishingOrbits A) = (Nat.card A).choose (Nat.card V) := by
  classical
  let := Fintype.ofFinite A
  rw [Nat.card_congr (rangeEquiv G all A), Nat.card_eq_fintype_card,
    Fintype.card_finset_len, Nat.card_eq_fintype_card (α := A)]

private lemma empty_all : allPerms (⊥ : SimpleGraph V) := fun _ _ _ => Iff.rfl
private lemma full_all : allPerms (⊤ : SimpleGraph V) := fun e _ _ => e.injective.ne_iff

private lemma multipart_natural : (⊤ : SimpleGraph V).HasNaturalLexAut (⊥ : SimpleGraph W) := by
  intro e p q
  have same (p q : V × W) :
      ((⊤ : SimpleGraph V).lexProduct (⊥ : SimpleGraph W)).Adj p q ↔ p.1 ≠ q.1 := by
    simp [lex_adj]
  exact not_iff_not.mp (by simpa only [← same] using (e.map_adj_iff (v := p) (w := q)))

/-- **Orbit counts and palette thresholds for equal cliques and complete multipartite graphs.**
For $r$ disjoint $m$-cliques, or its complement with $r$ independent parts of size $m>0$,
a $k$-palette suffices exactly when $r\le\binom{k}{m}$. In both cases the number of
inequivalent distinguishing labelings is $\binom{\binom{k}{m}}{r}$, counting permutations
of vertices but not renamings of colors. No requirement that each color be used is imposed.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4), and
  [Cor. 2.4, p. 6](https://arxiv.org/pdf/math/0601414v1#page=6), for the minimum palette with a
  symmetric inner action. Taking the symmetric base on the parts gives the stated binomial
  threshold.
- Ahmadi, Alinaghipour and Shekarriz, [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4) and
  [Thm. 5.1, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13), for the complete-graph orbit
  count and graph minimum. The nested binomial orbit count is deduced here: each part receives
  one $m$-element color set, and the $r$ distinct sets form an unordered family. -/
public theorem equal_parts_distinguishing (V W : Type*) [Finite V] [Finite W] [Nonempty W] (k : ℕ) :
    let U := (⊥ : SimpleGraph V).lexProduct (⊤ : SimpleGraph W)
    let B := (⊤ : SimpleGraph V).lexProduct (⊥ : SimpleGraph W)
    let m := k.choose (Nat.card W)
    ((U.distinguishingNumber ≤ k ↔ Nat.card V ≤ m) ∧
      Nat.card (U.DistinguishingOrbits (Fin k)) = m.choose (Nat.card V)) ∧
    ((B.distinguishingNumber ≤ k ↔ Nat.card V ≤ m) ∧
      Nat.card (B.DistinguishingOrbits (Fin k)) = m.choose (Nat.card V)) := by
  classical
  have each (X : SimpleGraph V) (Y : SimpleGraph W) (nat : X.HasNaturalLexAut Y)
      (a : allPerms X) (b : allPerms Y) :
      ((X.lexProduct Y).distinguishingNumber ≤ k ↔ Nat.card V ≤ k.choose (Nat.card W)) ∧
        Nat.card ((X.lexProduct Y).DistinguishingOrbits (Fin k)) =
          (k.choose (Nat.card W)).choose (Nat.card V) := by
    let : Finite (Y.DistinguishingOrbits (Fin k)) := Quotient.finite _
    rw [distinguishingNumber_lexProduct_le_iff X Y nat, all_number X a, all_count Y b, Nat.card_fin,
      Nat.card_congr (distinguishingOrbitsLexEquiv X Y nat (Fin k)),
      all_count X a, all_count Y b, Nat.card_fin]
    exact ⟨Iff.rfl, rfl⟩
  have mp := multipart_natural (V := V) (W := W)
  exact ⟨each _ _ (by simpa using dual_natural _ _ mp) empty_all full_all,
    each _ _ mp full_all empty_all⟩

/-- **Distinguishing a disjoint union of connected copies.** For $r$ nonempty connected
copies of $H$, let $b$ be the number of inequivalent distinguishing labelings of $H$ from
an alphabet of $k$ named colors. The union admits a distinguishing labeling exactly if
$r\le b$, and it has precisely $\binom{b}{r}$ inequivalent ones. The empty base ($r=0$)
gives the empty union, with one empty labeling.

Sources:
- [Chan (2006)](https://doi.org/10.1007/s10801-006-0006-7),
  [Thm. 2.3 and proof, pp. 4–6](https://arxiv.org/pdf/math/0601414v1#page=4), specialized to a
  symmetric base, and Ahmadi, Alinaghipour and Shekarriz,
  [§2, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4) and
  [Thm. 5.1, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13), for the graph formula. The orbit
  count follows here by choosing an unordered set of distinct component patterns. -/
public theorem connected_copies_distinguishing (I : Type*) [Finite I] [Finite W] (h : H.Connected)
    (k : ℕ) : let U := (⊥ : SimpleGraph I).lexProduct H
    let b := Nat.card (H.DistinguishingOrbits (Fin k))
    (U.distinguishingNumber ≤ k ↔ Nat.card I ≤ b) ∧
      Nat.card (U.DistinguishingOrbits (Fin k)) = b.choose (Nat.card I) := by
  classical
  let := h.nonempty
  let : Finite (H.DistinguishingOrbits (Fin k)) := Quotient.finite _
  have sep : Function.Injective (⊤ : SimpleGraph I).neighborSet := by
    intro x y eq; by_contra ne
    exact (⊤ : SimpleGraph I).loopless.irrefl y ((Set.ext_iff.mp eq y).mp ne)
  have nat : (⊥ : SimpleGraph I).HasNaturalLexAut H := (hasNaturalLexAut_iff _ _).mpr
    ⟨fun hn => (hn h.preconnected).elim, fun _ => by simpa using sep⟩
  exact ⟨by rw [distinguishingNumber_lexProduct_le_iff _ _ nat, all_number _ empty_all], by
    rw [Nat.card_congr (distinguishingOrbitsLexEquiv _ _ nat (Fin k)), all_count _ empty_all]⟩

/-- **Unique coordinate description of natural product automorphisms.** Every automorphism
of a fiber-preserving product with nonempty fibers can be written in exactly one way as
$(x, y)\mapsto(\alpha(x),\beta_x(y))$, where $\alpha$ is a base automorphism and $\beta_x$
is an automorphism of the inner graph for each $x$. The fiber permutations are indexed by
the source vertex, not its image.

Sources:
- Sabidussi (1959, 1961), via Árnadóttir et al.,
  [Lemma 4.1 and Thm. 4.2, pp. 12–13](https://arxiv.org/pdf/2402.12344v2#page=12); compare the
  coordinate action in Alikhani and Soltani,
  [Def. 1.1 and Thm. 1.2, p. 2](https://arxiv.org/pdf/1606.08184v1#page=2), and the graph
  application in [Chan, p. 4](https://arxiv.org/pdf/math/0601414v1#page=4).
- Ahmadi, Alinaghipour and Shekarriz, [§5, p. 13](https://arxiv.org/pdf/1910.12102v2#page=13),
  for Hemminger’s terminology. Here the inner automorphism is indexed by the source vertex. -/
public theorem existsUnique_lex_aut_coordinates [Nonempty W] (nat : G.HasNaturalLexAut H)
    (e : G.lexProduct H ≃g G.lexProduct H) : ∃! q : (G ≃g G) × (V → H ≃g H),
      ∀ (x : V) (y : W), e (x, y) = (q.1 x, q.2 x y) := by
  obtain ⟨a, f, form⟩ := split_aut G H nat e
  exact ⟨(a, f), form, fun b hb => (automorphism_coords G H nat).1 (RelIso.ext fun p =>
    (hb p.1 p.2).symm.trans (form p.1 p.2))⟩

/-- **Complete and edgeless graph labelings.** On either graph with $n$ vertices every
distinguishing labeling uses $n$ different colors. The distinguishing number is $n$ and
the number of inequivalent distinguishing labelings from a $k$-color palette is
$\binom{k}{n}$. Thus the formula includes $k<n$ and the empty graph on no vertices.

Source: Ahmadi, Alinaghipour and Shekarriz, [§2, complete-graph orbit count, p. 4](https://arxiv.org/pdf/1910.12102v2#page=4).
Complementing the graph does not change its vertex automorphisms. -/
public theorem distinguishing_uniform_graph (V : Type*) [Finite V] (k : ℕ) :
    ∀ G : SimpleGraph V, G = ⊤ ∨ G = ⊥ → G.distinguishingNumber = Nat.card V ∧
      Nat.card (G.DistinguishingOrbits (Fin k)) = k.choose (Nat.card V) ∧
      ∀ c : V → Fin k, G.IsDistinguishing c ↔ Function.Injective c := by
  intro G eq
  have all : allPerms G := eq.elim (fun h => h ▸ full_all) (fun h => h ▸ empty_all)
  exact ⟨all_number G all, by simpa using all_count (A := Fin k) G all,
    fun _ => unrestricted_iff G all⟩

end SimpleGraph

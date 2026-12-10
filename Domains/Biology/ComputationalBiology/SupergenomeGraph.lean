/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Alignment.Supergenome
public import Mathlib.Logic.Relation

/-!
# Block projections and paths of the supergenome graph

Gärtner, Höner zu Siederdissen, Müller and Stadler, *Coordinate systems for supergenomes*
(2018), Definitions 1–5 and Lemma 1. We use the positional alignment model of
`Cslib.Bioinformatics.Alignment.Supergenome`: a row is a nonempty aligned interval on one
contig, with zero-based half-open physical endpoints. A block can be absent from an assembly.
The vertices of the colored quiver are blocks, not rows; `Assembly.Edge` is its arrow predicate
at a specified color. Path decompositions include singleton visits but exclude absent blocks.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.ComputationalBiology.SupergenomeGraph

open Cslib.Bioinformatics.Alignment.Supergenome

variable {n : ℕ} {width : Fin n → ℕ} (A : Assembly width)

/-- For an assembly $G$ and block $B$, the set of row identifiers in $G$ labelled by $B$.
This is the row set before taking the positional union in Gärtner et al. (2018), immediately
before Definition 1. -/
def projection (b : Fin n) : Set (Fin A.rows) := {r | A.block r = b}

/-- For an assembly $G$ and block $B$, the set of contig-position pairs covered by at least
one row of $B$ in $G$, ignoring strand. This is the positional union defining the projection
in Gärtner et al. (2018), immediately before Definition 1. -/
def support (b : Fin n) : Set A.Position :=
  {p | ∃ r ∈ projection A b, A.Covers r p.1 p.2}

/-- A finite multiple alignment is a supergenome exactly when, in each assembly, every physical
position belongs to a block support, distinct blocks have disjoint supports, and each block
projection has at most one row. Irredundancy is about positions, not just row identifiers.
Source: Gärtner et al. (2018), Definitions 1 and 2, in the finite row-and-support model. -/
theorem isSupergenome_iff {g : ℕ} (M : MultipleAlignment g n) :
    M.IsSupergenome ↔ ∀ G, let A := M.assembly G
      (∀ p : A.Position, ∃ b, p ∈ support A b) ∧
      (∀ b d, b ≠ d → Disjoint (support A b) (support A d)) ∧
      (∀ b, (projection A b).Subsingleton) := by
  constructor
  · intro h G
    let A := M.assembly G
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨c,p⟩
      obtain ⟨r,hr⟩ := (h G).complete c p
      exact ⟨A.block r, r, rfl, hr⟩
    · intro b d hbd
      apply Set.disjoint_left.mpr
      rintro p ⟨r,hr,hp⟩ ⟨s,hs,hq⟩
      exact hbd (hr.symm.trans (((h G).irredundant r s p.1 p.2 hp hq).trans hs))
    · intro b r hr s hs
      exact (h G).oneRow (hr.trans hs.symm)
  · intro h G
    let A := M.assembly G
    obtain ⟨cover, disj, single⟩ := h G
    constructor
    · intro c p
      obtain ⟨_,r,_,hr⟩ := cover ⟨c,p⟩
      exact ⟨r,hr⟩
    · intro r s c p hr hs
      have bd := A.bounded r
      rw [hr.1] at bd
      let x : A.Position := ⟨c, p, hr.2.2.trans_le bd⟩
      by_contra hne
      have hx : x ∈ support A (A.block r) := ⟨r,rfl,hr⟩
      exact Set.disjoint_left.mp (disj _ _ hne) hx ⟨s,rfl,hs⟩
    · intro r s he
      exact single (A.block s) he rfl

/-- For a contig $c$ in assembly $G$, the set of blocks with at least one row on $c$.
This set records the blocks visiting a fixed contig in the setting of Gärtner et al. (2018),
Lemma 1. -/
def blocksOn (c : Fin A.contigs) : Set (Fin n) :=
  {b | ∃ r ∈ projection A b, A.contig r = c}

/-- In an assembly $G$, block $B$ is before block $D$ if there are rows $r$ of $B$ and $s$ of
$D$ on the same contig such that $r$ starts strictly before $s$ and its exclusive end is
strictly before the exclusive end of $s$.
This lifts the strict two-endpoint order before Lemma 1 of Gärtner et al. (2018) to blocks by
choosing row witnesses. -/
def BlockBefore (b d : Fin n) : Prop :=
  ∃ r ∈ projection A b, ∃ s ∈ projection A d, A.Before r s

private theorem before_irrefl (one : Function.Injective A.block) (b : Fin n) :
    ¬ BlockBefore A b b := by
  rintro ⟨r,hr,s,hs,h⟩
  obtain rfl := one (hr.trans hs.symm)
  exact (lt_irrefl _) h.2.1

private theorem before_trans (one : Function.Injective A.block) {a b d : Fin n}
    (hab : BlockBefore A a b) (hbd : BlockBefore A b d) : BlockBefore A a d := by
  obtain ⟨r,hr,s,hs,hrs⟩ := hab
  obtain ⟨s',hs',t,ht,hst⟩ := hbd
  obtain rfl := one (hs.trans hs'.symm)
  exact ⟨r,hr,t,ht,hrs.1.trans hst.1, hrs.2.1.trans hst.2.1, hrs.2.2.trans hst.2.2⟩

/-- In a complete, irredundant assembly with at most one row per block, the physical block
order on the blocks visiting any fixed contig is irreflexive, transitive and total on
unequal pairs. Source: Gärtner et al. (2018), Lemma 1(ii), in block form. -/
theorem strictTotalOrderOnContig (h : A.Valid) (c : Fin A.contigs) :
    (∀ b : blocksOn A c, ¬ BlockBefore A b b) ∧
    (∀ a b d : blocksOn A c, BlockBefore A a b → BlockBefore A b d → BlockBefore A a d) ∧
    (∀ b d : blocksOn A c, b ≠ d → BlockBefore A b d ∨ BlockBefore A d b) := by
  refine ⟨fun b ↦ before_irrefl A h.oneRow b, fun _ _ _ ↦ before_trans A h.oneRow, ?_⟩
  intro b d hne
  obtain ⟨r,hr,hc⟩ := b.property
  obtain ⟨s,hs,hd⟩ := d.property
  have ne : r ≠ s := fun he ↦ hne (Subtype.ext (hr.symm.trans ((congrArg A.block he).trans hs)))
  rcases A.before_or_before h (hc.trans hd.symm) ne with lt | gt
  · exact Or.inl ⟨r,hr,s,hs,lt⟩
  · exact Or.inr ⟨s,hs,r,hr,gt⟩

private theorem edge_before {b d : Fin n} (e : A.Edge b d) : BlockBefore A b d := by
  obtain ⟨r,s,hr,hs,h⟩ := e
  exact ⟨r,hr,s,hs,h.1⟩

private theorem in_unique (h : A.Valid) {a b d : Fin n} (ea : A.Edge a d) (eb : A.Edge b d) :
    a = b := by
  obtain ⟨r,t,rfl,rfl,hr⟩ := ea
  obtain ⟨s,u,rfl,hu,hs⟩ := eb
  obtain rfl := h.oneRow hu
  exact congrArg A.block (A.predecessor_unique h hr hs)

private theorem out_unique (h : A.Valid) {a b d : Fin n} (ea : A.Edge d a) (eb : A.Edge d b) :
    a = b := by
  obtain ⟨t,r,rfl,rfl,hr⟩ := ea
  obtain ⟨u,s,hu,rfl,hs⟩ := eb
  obtain rfl := h.oneRow hu
  exact congrArg A.block (A.successor_unique h hr hs)

open Classical in
/-- In a complete, irredundant assembly with at most one row per block, every block (even an
absent block) has at most one incoming and at most one outgoing edge of this color.
Source: Gärtner et al. (2018), Lemma 1(iii), in block form. -/
theorem colorDegreeBounds (h : A.Valid) (b : Fin n) :
    (Finset.univ.filter fun d ↦ A.Edge d b).card ≤ 1 ∧
    (Finset.univ.filter fun d ↦ A.Edge b d).card ≤ 1 := by
  constructor
  · exact Finset.card_le_one.mpr fun _ hx _ hy ↦
      in_unique A h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
  · exact Finset.card_le_one.mpr fun _ hx _ hy ↦
      out_unique A h (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2

/-- In a complete, irredundant assembly with at most one row per block, if a block $B$ is
adjacent in this color to two distinct blocks $A$ and $D$, then $B$ lies strictly between
$A$ and $D$ in the physical block order, in one of the two orientations.
Source: Gärtner et al. (2018), Lemma 1(iv), in block form. -/
theorem betweenOfAdjacent (h : A.Valid) {a b d : Fin n} (hne : a ≠ d)
    (ha : A.Edge a b ∨ A.Edge b a) (hd : A.Edge d b ∨ A.Edge b d) :
    (BlockBefore A a b ∧ BlockBefore A b d) ∨ (BlockBefore A d b ∧ BlockBefore A b a) := by
  rcases ha with ha | ha <;> rcases hd with hd | hd
  · exact (hne (in_unique A h ha hd)).elim
  · exact Or.inl ⟨edge_before A ha, edge_before A hd⟩
  · exact Or.inr ⟨edge_before A hd, edge_before A ha⟩
  · exact (hne (out_unique A h ha hd)).elim

/-- If an assembly has at most one row per block, there is no nonempty directed walk of its
color from any block back to itself. Neither completeness nor irredundancy is needed here.
Derived here from the physical interval order and the edges of Gärtner et al. (2018),
Definition 5; the weaker hypothesis is not the hypothesis of their Lemma 1. -/
theorem colorAcyclic (one : Function.Injective A.block) (b : Fin n) :
    ¬ Relation.TransGen A.Edge b b := by
  have inc {x y : Fin n} (walk : Relation.TransGen A.Edge x y) : BlockBefore A x y := by
    induction walk with
    | single e => exact edge_before A e
    | tail _ e ih => exact before_trans A one ih (edge_before A e)
  exact fun walk ↦ before_irrefl A one b (inc walk)

/-- For a supergenome and a fixed assembly, the visited blocks are in bijection with ranks on
its contigs, identifying every row's rank with its block. A contig has ranks exactly when it
has positive physical length. On *all* blocks, including absent ones, an edge of this color
exists exactly between the images of successive ranks on one contig.
Source: Gärtner et al. (2018), the path observation following Definition 5; the finite-rank
formulation and the zero-length convention are made explicit here. -/
theorem colorPathDecomposition {g : ℕ} {M : MultipleAlignment g n}
    (h : M.IsSupergenome) (G : Fin g) :
    let A := M.assembly G
    ∃ v : A.Rank ≃ A.Visited,
      (∀ r, (v (A.rank r)).val = A.block r) ∧
      (∀ c, 0 < (A.starts c).card ↔ 0 < A.length c) ∧
      ∀ b d, A.Edge b d ↔ ∃ c, ∃ i j : Fin (A.starts c).card,
        (v ⟨c,i⟩).val = b ∧ (v ⟨c,j⟩).val = d ∧ i.val + 1 = j.val := by
  let A := M.assembly G
  let v := A.pathVertices (h G)
  refine ⟨v, A.pathVertices_rank (h G), A.card_starts_pos_iff (h G).complete, ?_⟩
  intro b d
  constructor
  · rintro ⟨r,s,rfl,rfl,hrs⟩
    rcases hr : A.rank r with ⟨c,i⟩
    rcases hs : A.rank s with ⟨e,j⟩
    have vr : (v ⟨c,i⟩).val = A.block r := hr ▸ A.pathVertices_rank (h G) r
    have vs : (v ⟨e,j⟩).val = A.block s := hs ▸ A.pathVertices_rank (h G) s
    have edge : A.Edge (v ⟨c,i⟩) (v ⟨e,j⟩) := by
      rw [vr, vs]
      exact ⟨r,s,rfl,rfl,hrs⟩
    obtain ⟨he,k⟩ := (A.edge_pathVertices_iff (h G) ⟨c,i⟩ ⟨e,j⟩).mp edge
    obtain rfl : c = e := he
    exact ⟨c,i,j,vr,vs,k⟩
  · rintro ⟨c,i,j,rfl,rfl,k⟩
    exact (A.edge_pathVertices_iff (h G) ⟨c,i⟩ ⟨c,j⟩).mpr ⟨rfl,k⟩

/-- A coordinate order, specified by a permutation giving the rank of each block of a multiple
alignment, respects betweenness if, in every assembly, whenever a block $B$ is adjacent in
that color to two distinct blocks $A$ and $D$, the rank of $B$ lies strictly between the
ranks of $A$ and $D$ in either orientation.
This is a local condition on same-colour neighbours in the graph of Gärtner et al. (2018),
Definition 5; Definition 3 describes physical betweenness of intervals, not just neighbours. -/
def RespectsBetweenness {g : ℕ} (M : MultipleAlignment g n) (rank : Equiv.Perm (Fin n)) : Prop :=
  ∀ (G : Fin g) (a b d : Fin n), a ≠ d →
    ((M.assembly G).Edge a b ∨ (M.assembly G).Edge b a) →
    ((M.assembly G).Edge d b ∨ (M.assembly G).Edge b d) →
    (rank a < rank b ∧ rank b < rank d) ∨ (rank d < rank b ∧ rank b < rank a)

end Domains.Biology.ComputationalBiology.SupergenomeGraph

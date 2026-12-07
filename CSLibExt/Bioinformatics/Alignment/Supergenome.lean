/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Combinatorics.Quiver.Basic

/-!
# Supergenome coordinates and assembly-colored paths

Gärtner, Höner zu Siederdissen, Müller and Stadler, *Coordinate systems for supergenomes*
(2018), <https://doi.org/10.1186/s13015-018-0133-4>: Definitions 1, 2 and 5, Lemma 1,
the coordinate map following Definition 1, and the directed-path observation following Definition 5.
Rows are positional: their occupied columns represent consecutive bases on one contig,
read in either direction. No equality or uniqueness of the letters at those bases is needed.
We use zero-based half-open intervals in place of one-based inclusive endpoints.
-/

@[expose] public section

namespace Cslib.Bioinformatics.Alignment.Supergenome

/-- One assembly in a multiple alignment, with finitely many contigs of specified lengths.
Each row specifies a block, a contig, a physical start, a strand, and a nonempty set of occupied
columns within the block's shared width. It spans one position per occupied column, starting at
`start r`; its exclusive end is at most the contig length. On a reverse row the occupied columns
are read in decreasing order as physical positions increase. Other columns are gaps in that row;
a block absent from the assembly has no row. -/
structure Assembly {n : ℕ} (width : Fin n → ℕ) where
  contigs : ℕ
  length : Fin contigs → ℕ
  rows : ℕ
  block : Fin rows → Fin n
  contig : Fin rows → Fin contigs
  start : Fin rows → ℕ
  reverse : Fin rows → Bool
  occupied (r : Fin rows) : Finset (Fin (width (block r)))
  nonempty (r : Fin rows) : (occupied r).Nonempty
  bounded (r : Fin rows) : start r + (occupied r).card ≤ length (contig r)

namespace Assembly

variable {n : ℕ} {width : Fin n → ℕ} (A : Assembly width)

/-- Exclusive physical endpoint, independent of strand. -/
def stop (r : Fin A.rows) : ℕ := A.start r + (A.occupied r).card

/-- Row `r` covers position `p` of contig `c` exactly when its contig is `c` and
`start r ≤ p < stop r`, regardless of strand. -/
def Covers (r : Fin A.rows) (c : Fin A.contigs) (p : ℕ) : Prop :=
  A.contig r = c ∧ A.start r ≤ p ∧ p < A.stop r

/-- Every position of every contig is represented. -/
def Complete : Prop := ∀ c (p : Fin (A.length c)), ∃ r, A.Covers r c p

/-- Supports of distinct blocks are disjoint, independently of strand. -/
def Irredundant : Prop := ∀ r s c p, A.Covers r c p → A.Covers s c p → A.block r = A.block s

/-- The three supergenome conditions on one assembly. The third is uniqueness of a *row*
per block across all contigs, not injectivity of a position-to-column map. -/
structure Valid : Prop where
  complete : A.Complete
  irredundant : A.Irredundant
  oneRow : Function.Injective A.block

/-- The physical offset of a base selects a non-gap column in forward or reversed order. -/
def column (r : Fin A.rows) (i : Fin (A.occupied r).card) : Fin (width (A.block r)) :=
  (A.occupied r).orderEmbOfFin rfl (if A.reverse r then i.rev else i)

/-- Different physical offsets in one row select different columns, on either strand. -/
theorem column_injective (r : Fin A.rows) : Function.Injective (A.column r) := by
  intro i j h
  unfold column at h
  replace h := ((A.occupied r).orderEmbOfFin rfl).injective h
  split at h
  · exact Fin.rev_injective h
  · exact h

/-- A physical position is local to one particular contig. -/
abbrev Position := (c : Fin A.contigs) × Fin (A.length c)

/-- Recover the physical coordinate from the row and the offset measured from its left end. -/
def position (r : Fin A.rows) (i : Fin (A.occupied r).card) : A.Position :=
  ⟨A.contig r, A.start r + i.val, lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (A.bounded r)⟩

private theorem covers_position (r : Fin A.rows) (i : Fin (A.occupied r).card) :
    A.Covers r (A.position r i).1 (A.position r i).2 :=
  ⟨rfl, Nat.le_add_right _ _, Nat.add_lt_add_left i.isLt _⟩

/-- In a valid assembly (complete, with disjoint supports for distinct blocks and at most one row
per block), row-offset pairs correspond bijectively to physical positions. -/
theorem position_bijective (h : A.Valid) :
    Function.Bijective (fun x : (r : Fin A.rows) × Fin (A.occupied r).card ↦
      A.position x.1 x.2) := by
  constructor
  · rintro ⟨r,i⟩ ⟨s,j⟩ (eq : A.position r i = A.position s j)
    have hs := A.covers_position s j
    rw [← eq] at hs
    obtain rfl := h.oneRow (h.irredundant _ _ _ _ (A.covers_position r i) hs)
    have e := congrArg (fun x : A.Position ↦ x.2.val) eq
    have : i = j := Fin.ext (Nat.add_left_cancel e)
    cases this
    rfl
  · rintro ⟨c,p⟩
    obtain ⟨r,hc,lo,hi⟩ := h.complete c p
    subst c
    change p.val < A.start r + (A.occupied r).card at hi
    refine ⟨⟨r, ⟨p.val - A.start r, by omega⟩⟩, ?_⟩
    exact congrArg (Sigma.mk (A.contig r)) (Fin.ext (Nat.add_sub_of_le lo))

private theorem cell_injective (h : A.Valid) : Function.Injective (fun
    (x : (r : Fin A.rows) × Fin (A.occupied r).card) ↦
      (⟨A.block x.1, A.column x.1 x.2⟩ : (b : Fin n) × Fin (width b))) := by
  rintro ⟨r,i⟩ ⟨s,j⟩ e
  obtain rfl := h.oneRow (congrArg Sigma.fst e)
  have hc : A.column r i = A.column r j := eq_of_heq (Sigma.mk.inj e).2
  obtain rfl := A.column_injective r hc
  rfl

/-- For a valid assembly, the map from physical positions to block-column pairs is injective.
Each position determines a unique covering row and an offset in that row. -/
noncomputable def coordinate (h : A.Valid) : A.Position ↪ ((b : Fin n) × Fin (width b)) :=
  ((Equiv.ofBijective _ (A.position_bijective h)).symm.toEmbedding).trans
    ⟨fun x ↦ ⟨A.block x.1, A.column x.1 x.2⟩, by exact A.cell_injective h⟩

/-- In a valid assembly, a position at offset `i` in row `r` maps to that row's block and
the column selected by its oriented gap map. -/
theorem coordinate_position (h : A.Valid) (r : Fin A.rows) (i : Fin (A.occupied r).card) :
    A.coordinate h (A.position r i) = ⟨A.block r, A.column r i⟩ :=
  congrArg (fun (x : (r : Fin A.rows) × Fin (A.occupied r).card) ↦
    (⟨A.block x.1, A.column x.1 x.2⟩ : (b : Fin n) × Fin (width b)))
    ((Equiv.ofBijective _ (A.position_bijective h)).symm_apply_apply ⟨r,i⟩)

private theorem start_lt_stop (r : Fin A.rows) : A.start r < A.stop r :=
  Nat.lt_add_of_pos_right (Finset.card_pos.mpr (A.nonempty r))

private theorem same_start (h : A.Valid) {r s : Fin A.rows}
    (c : A.contig r = A.contig s) (e : A.start r = A.start s) : r = s := by
  apply h.oneRow (h.irredundant r s (A.contig s) (A.start r) ?_ ?_)
  · exact ⟨c, le_rfl, A.start_lt_stop r⟩
  · exact ⟨rfl, e.ge, e ▸ A.start_lt_stop s⟩

/-- In a valid assembly, if two rows on the same contig have different starts, the row that
starts first has exclusive endpoint at or before the other row's start. -/
theorem stop_le_start (h : A.Valid) {r s : Fin A.rows} (c : A.contig r = A.contig s)
    (e : A.start r < A.start s) : A.stop r ≤ A.start s := by
  by_contra! hover
  have same := h.oneRow (h.irredundant r s (A.contig s) (A.start s)
    ⟨c, e.le, hover⟩ ⟨rfl, le_rfl, A.start_lt_stop s⟩)
  exact e.ne (congrArg A.start same)

/-- Row `r` is before row `s` exactly when both lie on the same contig, `start r < start s`,
and their exclusive ends satisfy `stop r < stop s`. -/
def Before (r s : Fin A.rows) : Prop :=
  A.contig r = A.contig s ∧ A.start r < A.start s ∧ A.stop r < A.stop s

/-- An immediate predecessor in the physical order; this definition uses no sorting or ranks. -/
def Precedes (r s : Fin A.rows) : Prop :=
  A.Before r s ∧ ¬ ∃ t, A.Before r t ∧ A.Before t s

/-- The starts of the actual rows on this contig. -/
def starts (c : Fin A.contigs) : Finset ℕ :=
  (Finset.univ.filter fun r ↦ A.contig r = c).image A.start

private theorem mem_starts {c : Fin A.contigs} {p : ℕ} :
    p ∈ A.starts c ↔ ∃ r, A.contig r = c ∧ A.start r = p := by simp [starts]

/-- Vertices indexed by contig and rank in the sorted set of physical starts. -/
abbrev Rank := (c : Fin A.contigs) × Fin (A.starts c).card

private def startKey (r : Fin A.rows) : (c : Fin A.contigs) × (A.starts c) :=
  ⟨A.contig r, A.start r, (A.mem_starts).2 ⟨r, rfl, rfl⟩⟩

private theorem startKey_bijective (h : A.Valid) : Function.Bijective A.startKey := by
  constructor
  · intro r s e
    exact A.same_start h (congrArg Sigma.fst e) (congrArg (fun x ↦ x.2.val) e)
  · rintro ⟨c,k,hk⟩
    obtain ⟨r, hc, rfl⟩ := A.mem_starts.mp hk
    subst c
    exact ⟨r,rfl⟩

/-- Rank a row by its start among the rows of *its own* contig. -/
def rank (r : Fin A.rows) : A.Rank :=
  ⟨A.contig r, ((A.starts (A.contig r)).orderIsoOfFin rfl).symm
    ⟨A.start r, by exact A.mem_starts.mpr ⟨r,rfl,rfl⟩⟩⟩

/-- In a valid assembly, each pair of a contig and a rank on it identifies exactly one row. -/
theorem rank_bijective (h : A.Valid) : Function.Bijective A.rank :=
  (Equiv.sigmaCongrRight (fun c ↦ ((A.starts c).orderIsoOfFin rfl).symm.toEquiv)).bijective.comp
    (A.startKey_bijective h)

/-- Reading the sorted set of starts at a row's rank recovers its physical left endpoint. -/
theorem start_at_rank (r : Fin A.rows) :
    (A.starts (A.contig r)).orderEmbOfFin rfl (A.rank r).2 = A.start r :=
  congrArg Subtype.val (((A.starts (A.contig r)).orderIsoOfFin rfl).apply_symm_apply _)

private theorem before_iff (h : A.Valid) (r s : Fin A.rows) :
    A.Before r s ↔ A.contig r = A.contig s ∧ A.start r < A.start s :=
  ⟨fun e ↦ ⟨e.1,e.2.1⟩, fun ⟨c,e⟩ ↦ ⟨c,e,(A.stop_le_start h c e).trans_lt (A.start_lt_stop s)⟩⟩

/-- In a valid assembly, distinct rows on one contig are strictly ordered by both endpoints. -/
theorem before_or_before (h : A.Valid) {r s : Fin A.rows} (hc : A.contig r = A.contig s)
    (hne : r ≠ s) : A.Before r s ∨ A.Before s r := by
  rcases lt_trichotomy (A.start r) (A.start s) with lt | eq | gt
  · exact Or.inl ((A.before_iff h r s).2 ⟨hc,lt⟩)
  · exact (hne (A.same_start h hc eq)).elim
  · exact Or.inr ((A.before_iff h s r).2 ⟨hc.symm,gt⟩)

private def startAt (x : A.Rank) : ℕ := (A.starts x.1).orderEmbOfFin rfl x.2

private theorem lt_startAt_iff {x y : A.Rank} (hc : x.1 = y.1) :
    A.startAt x < A.startAt y ↔ x.2.val < y.2.val := by
  obtain ⟨c,i⟩ := x
  obtain ⟨d,j⟩ := y
  obtain rfl : c = d := hc
  exact ((A.starts c).orderEmbOfFin rfl).lt_iff_lt

/-- In a valid assembly, one row precedes another in the strict two-endpoint order exactly when
they lie on the same contig and its sorted rank is smaller. -/
theorem before_iff_rank (h : A.Valid) (r s : Fin A.rows) :
    A.Before r s ↔ A.contig r = A.contig s ∧ (A.rank r).2.val < (A.rank s).2.val := by
  rw [A.before_iff h]
  refine and_congr_right fun hc ↦ ?_
  rw [← A.start_at_rank r, ← A.start_at_rank s]
  exact A.lt_startAt_iff (x := A.rank r) (y := A.rank s) hc

/-- In a valid assembly, `r` immediately precedes `s` exactly when they lie on the same contig
and the sorted rank of `s` is one more than that of `r`. -/
theorem precedes_iff_rank (h : A.Valid) (r s : Fin A.rows) :
    A.Precedes r s ↔ A.contig r = A.contig s ∧ (A.rank r).2.val + 1 = (A.rank s).2.val := by
  constructor
  · rintro ⟨hrs,hn⟩
    obtain ⟨hc,lt⟩ := (A.before_iff_rank h r s).1 hrs
    refine ⟨hc, ?_⟩
    by_contra! gap
    have bound := (A.rank s).2.isLt
    change (A.rank s).2.val < (A.starts (A.contig s)).card at bound
    rw [← hc] at bound
    let k : Fin (A.starts (A.contig r)).card := ⟨(A.rank r).2.val + 1, by omega⟩
    obtain ⟨t,ht⟩ := (A.rank_bijective h).surjective ⟨A.contig r,k⟩
    have ct : A.contig t = A.contig r := congrArg Sigma.fst ht
    have kt : (A.rank t).2.val = (A.rank r).2.val + 1 := congrArg (fun x ↦ x.2.val) ht
    exact hn ⟨t, (A.before_iff_rank h r t).2 ⟨ct.symm, by omega⟩,
      (A.before_iff_rank h t s).2 ⟨ct.trans hc, by omega⟩⟩
  · rintro ⟨hc,he⟩
    refine ⟨(A.before_iff_rank h r s).2 ⟨hc, by omega⟩, ?_⟩
    rintro ⟨t,h₁,h₂⟩
    have lt₁ := ((A.before_iff_rank h r t).1 h₁).2
    have lt₂ := ((A.before_iff_rank h t s).1 h₂).2
    omega

private theorem row_eq (h : A.Valid) {r s : Fin A.rows} (hc : A.contig r = A.contig s)
    (he : (A.rank r).2.val = (A.rank s).2.val) : r = s := by
  apply (A.rank_bijective h).injective
  generalize hx : A.rank r = x
  generalize hy : A.rank s = y
  change (A.rank r).1 = (A.rank s).1 at hc
  rw [hx, hy] at hc he
  rcases x with ⟨c,i⟩
  rcases y with ⟨d,j⟩
  obtain rfl : c = d := hc
  exact congrArg (Sigma.mk c) (Fin.ext he)

/-- In a valid assembly, each row has at most one immediate predecessor. -/
theorem predecessor_unique (h : A.Valid) {r s t : Fin A.rows}
    (hr : A.Precedes r t) (hs : A.Precedes s t) : r = s := by
  obtain ⟨cr,kr⟩ := (A.precedes_iff_rank h r t).1 hr
  obtain ⟨cs,ks⟩ := (A.precedes_iff_rank h s t).1 hs
  exact A.row_eq h (cr.trans cs.symm) (by omega)

/-- In a valid assembly, each row has at most one immediate successor. -/
theorem successor_unique (h : A.Valid) {r s t : Fin A.rows}
    (hr : A.Precedes t r) (hs : A.Precedes t s) : r = s := by
  obtain ⟨cr,kr⟩ := (A.precedes_iff_rank h t r).1 hr
  obtain ⟨cs,ks⟩ := (A.precedes_iff_rank h t s).1 hs
  exact A.row_eq h (cr.symm.trans cs) (kr.symm.trans ks)

/-- In a valid assembly, a row adjacent to two distinct rows lies strictly between them on
their common contig. -/
theorem between_of_neighbors (h : A.Valid) {r s t : Fin A.rows} (hne : r ≠ s)
    (hr : A.Precedes r t ∨ A.Precedes t r) (hs : A.Precedes s t ∨ A.Precedes t s) :
    (A.Before r t ∧ A.Before t s) ∨ (A.Before s t ∧ A.Before t r) := by
  rcases hr with hr | hr <;> rcases hs with hs | hs
  · exact (hne (A.predecessor_unique h hr hs)).elim
  · exact Or.inl ⟨hr.1, hs.1⟩
  · exact Or.inr ⟨hs.1, hr.1⟩
  · exact (hne (A.successor_unique h hr hs)).elim

/-- In a complete assembly, a contig has at least one row start if and only if its physical
length is positive. -/
theorem card_starts_pos_iff (h : A.Complete) (c : Fin A.contigs) :
    0 < (A.starts c).card ↔ 0 < A.length c := by
  rw [Finset.card_pos]
  constructor
  · rintro ⟨p,hp⟩
    obtain ⟨r,rfl,-⟩ := A.mem_starts.1 hp
    exact (Nat.zero_le _).trans_lt ((A.start_lt_stop r).trans_le (A.bounded r))
  · intro hp
    obtain ⟨r,hc,-⟩ := h c ⟨0,hp⟩
    exact ⟨A.start r, A.mem_starts.2 ⟨r,hc,rfl⟩⟩

/-- In a valid assembly, consecutive intervals on a contig abut: the predecessor's exclusive
endpoint equals the successor's start. -/
theorem stop_eq_start_of_precedes (h : A.Valid) {r s : Fin A.rows} (e : A.Precedes r s) :
    A.stop r = A.start s := by
  obtain ⟨hc, hs⟩ := (A.before_iff h r s).1 e.1
  apply le_antisymm (A.stop_le_start h hc hs)
  by_contra! gap
  have bound : A.stop r < A.length (A.contig s) :=
    gap.trans ((A.start_lt_stop s).trans_le (A.bounded s))
  obtain ⟨t, ct, lo, hi⟩ := h.complete _ ⟨A.stop r, bound⟩
  change A.start t ≤ A.stop r at lo
  change A.stop r < A.stop t at hi
  have crt := hc.trans ct.symm
  have lt : A.start r < A.start t := by
    rcases lt_trichotomy (A.start r) (A.start t) with lt | eq | gt
    · exact lt
    · obtain rfl := A.same_start h crt eq
      exact (lt_irrefl _ hi).elim
    · have := A.stop_le_start h crt.symm gt
      have := A.start_lt_stop r
      omega
  exact e.2 ⟨t, (A.before_iff h r t).2 ⟨crt,lt⟩, (A.before_iff h t s).2 ⟨ct,lo.trans_lt gap⟩⟩

/-- The directed edge of one color is witnessed by physically consecutive intervals. The
block names, not the row indices, are the vertices of the global graph. -/
def Edge (b d : Fin n) : Prop :=
  ∃ r s, A.block r = b ∧ A.block s = d ∧ A.Precedes r s

/-- The carrier of this color projection includes isolated visits, but not absent blocks. -/
abbrev Visited := Set.range A.block

/-- In a valid assembly, contig-rank pairs correspond bijectively to the blocks visited by
that assembly, including visits on one-row contigs. -/
noncomputable def pathVertices (h : A.Valid) : A.Rank ≃ A.Visited :=
  (Equiv.ofBijective A.rank (A.rank_bijective h)).symm.trans (Equiv.ofInjective A.block h.oneRow)

/-- In a valid assembly, the vertex at a row's rank on its contig is the block of that row. -/
@[simp] theorem pathVertices_rank (h : A.Valid) (r : Fin A.rows) :
    (A.pathVertices h (A.rank r)).val = A.block r :=
  congrArg A.block ((Equiv.ofBijective A.rank (A.rank_bijective h)).symm_apply_apply r)

/-- In a valid assembly, two participating vertices are joined by an edge from the first to the
second exactly when their ranks lie on the same contig and the second rank is one more than the
first. This gives one directed path per nonempty contig, including an isolated vertex for a
one-row contig; an empty contig contributes none. -/
theorem edge_pathVertices_iff (h : A.Valid) (x y : A.Rank) :
    A.Edge (A.pathVertices h x) (A.pathVertices h y) ↔ x.1 = y.1 ∧ x.2.val + 1 = y.2.val := by
  obtain ⟨r,rfl⟩ := (A.rank_bijective h).surjective x
  obtain ⟨s,rfl⟩ := (A.rank_bijective h).surjective y
  rw [A.pathVertices_rank, A.pathVertices_rank]
  refine Iff.trans ?_ (A.precedes_iff_rank h r s)
  constructor
  · rintro ⟨u,v,hu,hv,huv⟩
    obtain rfl := h.oneRow hu
    obtain rfl := h.oneRow hv
    exact huv
  · exact fun hrs ↦ ⟨r,s,rfl,rfl,hrs⟩

end Assembly

/-- A multiple alignment with finitely many assemblies and at least one row per block.
A block may have a single row. Its width may include columns unused by every row. -/
structure MultipleAlignment (colors blocks : ℕ) where
  width : Fin blocks → ℕ
  assembly : Fin colors → Assembly width
  represented (b : Fin blocks) : ∃ g r, (assembly g).block r = b

/-- A supergenome is complete, positionally irredundant, and visits each block at most once
per assembly. No compatibility is required between the orders of different colors. -/
def MultipleAlignment.IsSupergenome {colors blocks : ℕ}
    (M : MultipleAlignment colors blocks) : Prop :=
  ∀ g, (M.assembly g).Valid

/-- The directed multigraph on *all* blocks: an arrow is its assembly color with evidence of
physical succession. Two colors witnessing the same ordered pair are different arrows. -/
@[instance_reducible]
def MultipleAlignment.quiver {colors blocks : ℕ}
    (M : MultipleAlignment colors blocks) : Quiver (Fin blocks) :=
  ⟨fun b d ↦ {g : Fin colors // (M.assembly g).Edge b d}⟩

end Cslib.Bioinformatics.Alignment.Supergenome

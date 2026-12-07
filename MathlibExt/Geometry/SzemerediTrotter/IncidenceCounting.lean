/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ReduceModChar
import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Counting incidences through consecutive points on lines

For a finite set of points `P` and lines `L` with a linear order on the points, the points of each
line are listed in increasing order and consecutive points are joined, which gives the graph
`IncidenceAlgebra.incidenceGraph`. A list of `m` points has `m - 1` consecutive pairs, so the
number of incidences is at most the number of joined pairs plus the number of lines
(`incidences_le_consecutivePairs_add_lines`, `incidence_card_le_edge_card_add`, and for lines of an
affine space `affine_incidence_card_le_edge_card_add`). Two lines spanned by pairs of points that
share two distinct points are equal (`line_eq_of_two_points`). The file also contains
`edge_le_mul_rpow`, which turns `e ^ 3 ≤ p ^ 2 * l ^ 2` into `e ≤ p ^ (2 / 3) * l ^ (2 / 3)`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SzemerediTrotter

section

namespace IncidenceAlgebra
universe u

/-- A list of `m` points has `m - 1` consecutive pairs (natural subtraction, so none for the empty
list): `(points.zip (points.drop 1)).length = points.length - 1`. -/
theorem consecutivePairs_length {Point : Type u} (points : List Point) :
    (points.zip (points.drop 1)).length = points.length - 1 := by
  rw [List.length_zip, List.length_drop]
  exact Nat.min_eq_right (Nat.sub_le _ _)

/-- A list of points has at most one more entry than it has consecutive pairs:
`points.length ≤ (points.zip (points.drop 1)).length + 1`. -/
theorem points_le_consecutivePairs_add_one {Point : Type u} (points : List Point) :
    points.length ≤ (points.zip (points.drop 1)).length + 1 := by
  rw [consecutivePairs_length]
  omega

/-- In a list without repeated points, the consecutive pairs are pairwise distinct. -/
theorem consecutivePairs_nodup {Point : Type u} {points : List Point}
    (hpoints : points.Nodup) : (points.zip (points.drop 1)).Nodup := by
  induction points with
  | nil => simp
  | cons p tail ih =>
    obtain ⟨hp, htail⟩ := List.nodup_cons.mp hpoints
    cases tail with
    | nil => simp
    | cons q remaining =>
      change ((p, q) :: (q :: remaining).zip remaining).Nodup
      apply List.nodup_cons.mpr
      exact ⟨fun h => hp (List.of_mem_zip h).1, ih htail⟩

/-- In a list without repeated points, both endpoints of a consecutive pair occur in the list and
are distinct. (In `[0, 0]` the consecutive pair has equal endpoints.) -/
theorem consecutivePairs_endpoints {Point : Type u} {points : List Point} {p q : Point}
    (hpoints : points.Nodup) (hpair : (p, q) ∈ points.zip (points.drop 1)) :
    p ∈ points ∧ q ∈ points ∧ p ≠ q := by
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.nodup_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · cases heq
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ List.mem_cons_self,
          fun h => hfirst (h ▸ List.mem_cons_self)⟩
      · obtain ⟨hp, hq, hpq⟩ := ih htail hrest
        exact ⟨List.mem_cons_of_mem _ hp, List.mem_cons_of_mem _ hq, hpq⟩

/-- If the list is pairwise ordered by `rel` (earlier entries are `rel`-related to later ones),
every consecutive pair `(p, q)` satisfies `rel p q`. -/
theorem consecutivePairs_ordered {Point : Type u} {rel : Point → Point → Prop}
    {points : List Point} {p q : Point} (hpoints : points.Pairwise rel)
    (hpair : (p, q) ∈ points.zip (points.drop 1)) : rel p q := by
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        exact hfirst _ List.mem_cons_self
      · exact ih htail hrest

/-- If the list is pairwise ordered by an asymmetric relation `rel` (the relation used for
betweenness), no listed point `w` lies strictly between the endpoints of a consecutive pair
`(p, q)`, that is, `rel p w` and `rel w q` do not both hold. (In `[0, 2, 1]` for the usual order,
`0` and `2` are consecutive although `1` lies between them; this list is not ordered by `<`.) -/
theorem consecutivePairs_no_between {Point : Type u} {rel : Point → Point → Prop}
    (hasymm : ∀ {a b}, rel a b → ¬ rel b a)
    {points : List Point} {p q w : Point} (hpoints : points.Pairwise rel)
    (hpair : (p, q) ∈ points.zip (points.drop 1)) (hw : w ∈ points) :
    ¬ (rel p w ∧ rel w q) := by
  intro ⟨hpw, hwq⟩
  induction points with
  | nil => simp at hpair
  | cons first tail ih =>
    obtain ⟨hfirst, htail⟩ := List.pairwise_cons.mp hpoints
    cases tail with
    | nil => simp at hpair
    | cons second remaining =>
      change (p, q) ∈ (first, second) :: (second :: remaining).zip remaining at hpair
      rcases List.mem_cons.mp hpair with heq | hrest
      · rcases Prod.mk.inj heq with ⟨rfl, rfl⟩
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hpw hpw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hwq hwq
        exact hasymm ((List.pairwise_cons.mp htail).1 _ hw) hwq
      · rcases List.mem_cons.mp hw with rfl | hw
        · exact hasymm hpw (hfirst _ (List.of_mem_zip hrest).1)
        exact ih htail hrest hw

/-- For a list of point lists, one per line, the sum of the lengths of the lists is at most the
total number of consecutive pairs, counted with multiplicity over all lists, plus the number of
lists. -/
theorem incidences_le_consecutivePairs_add_lines {Point : Type u}
    (lines : List (List Point)) :
    lines.flatten.length ≤
      (lines.flatMap fun points => points.zip (points.drop 1)).length + lines.length := by
  induction lines with
  | nil => simp
  | cons points remaining ih =>
    simp only [List.flatten_cons, List.flatMap_cons, List.length_append, List.length_cons]
    have h := points_le_consecutivePairs_add_one points
    omega

/-- If every point list has no repeated points and any two different lists in `lines` share at most
one point (`hmeets`), the consecutive pairs of all the lists together, listed with multiplicity,
have no repeats. Both hypotheses are needed: the single list `[0, 1, 0, 1]` has the pair `(0, 1)`
twice. -/
theorem allConsecutivePairs_nodup {Point : Type u} {lines : List (List Point)}
    (hpoints : ∀ points ∈ lines, List.Nodup points)
    (hmeets : lines.Pairwise fun first second =>
      ∀ p q, p ∈ first → q ∈ first → p ∈ second → q ∈ second → p = q) :
    (lines.flatMap fun points => points.zip (points.drop 1)).Nodup := by
  induction lines with
  | nil => simp
  | cons first remaining ih =>
    obtain ⟨hfirstMeet, hremainingMeet⟩ := List.pairwise_cons.mp hmeets
    have hfirst := hpoints first List.mem_cons_self
    have hremaining : ∀ points ∈ remaining, List.Nodup points :=
      fun points h => hpoints points (List.mem_cons_of_mem _ h)
    rw [List.flatMap_cons, List.nodup_append]
    refine ⟨consecutivePairs_nodup hfirst, ih hremaining hremainingMeet, ?_⟩
    rintro ⟨p, q⟩ hpair _ hother rfl
    obtain ⟨second, hsecond, hsecondPair⟩ := List.mem_flatMap.mp hother
    obtain ⟨hp, hq, hpq⟩ := consecutivePairs_endpoints hfirst hpair
    obtain ⟨hp', hq', _⟩ := consecutivePairs_endpoints (hremaining second hsecond) hsecondPair
    exact hpq (hfirstMeet second hsecond p q hp hq hp' hq')

end IncidenceAlgebra


end

section

namespace IncidenceAlgebra

/-- Two lines that contain the same two distinct points coincide. -/
theorem line_eq_of_two_points {k V P : Type*} [DivisionRing k] [AddCommGroup V]
    [Module k V] [AddTorsor V P] {ℓ₁ ℓ₂ : AffineSubspace k P} {p q : P}
    (h₁ : ∃ a b : P, ℓ₁ = affineSpan k ({a, b} : Set P))
    (h₂ : ∃ a b : P, ℓ₂ = affineSpan k ({a, b} : Set P))
    (hp₁ : p ∈ ℓ₁) (hq₁ : q ∈ ℓ₁) (hp₂ : p ∈ ℓ₂) (hq₂ : q ∈ ℓ₂)
    (hpq : p ≠ q) : ℓ₁ = ℓ₂ := by
  obtain ⟨a, b, rfl⟩ := h₁
  obtain ⟨c, d, rfl⟩ := h₂
  exact (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₁ hq₁ hpq).symm.trans
    (affineSpan_pair_eq_of_mem_of_mem_of_ne hp₂ hq₂ hpq)

/-- For nonnegative reals `e, p, l`: if `e ^ 3 ≤ p ^ 2 * l ^ 2` then
`e ≤ p ^ (2 / 3) * l ^ (2 / 3)`. This turns a cubic edge estimate into a bound by real powers. -/
theorem edge_le_mul_rpow {e p l : ℝ} (he : 0 ≤ e) (hp : 0 ≤ p) (hl : 0 ≤ l)
    (h : e ^ (3 : ℕ) ≤ p ^ (2 : ℕ) * l ^ (2 : ℕ)) :
    e ≤ p ^ (2 / 3 : ℝ) * l ^ (2 / 3 : ℝ) := by
  have hcubed (x : ℝ) (hx : 0 ≤ x) :
      (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ (2 : ℕ) := by
    calc
      (x ^ (2 / 3 : ℝ)) ^ (3 : ℕ) = x ^ ((2 / 3 : ℝ) * (3 : ℝ)) := by
        exact (Real.rpow_mul_natCast hx _ 3).symm
      _ = x ^ ((2 : ℕ) : ℝ) := by
        have hexponent : (2 / 3 : ℝ) * 3 = ((2 : ℕ) : ℝ) := by norm_num
        rw [hexponent]
      _ = x ^ (2 : ℕ) := Real.rpow_natCast x 2
  have hnonneg : 0 ≤ p ^ (2 / 3 : ℝ) * l ^ (2 / 3 : ℝ) :=
    mul_nonneg (Real.rpow_nonneg hp _) (Real.rpow_nonneg hl _)
  apply (pow_le_pow_iff_left₀ he hnonneg (by decide : (3 : ℕ) ≠ 0)).mp
  rw [mul_pow, hcubed p hp, hcubed l hl]
  exact h

end IncidenceAlgebra


end

section

noncomputable section

namespace IncidenceAlgebra

section

variable {Point Line : Type*} [LinearOrder Point]
variable (P : Finset Point) (L : Finset Line) (onLine : Point → Line → Prop)
variable [DecidableRel onLine]

/-- The list of the points of `P` incident to the line `ℓ` (those `p` with `onLine p ℓ`), sorted in
increasing order. All lines use the same order, so a consecutive pair has one orientation and an
undirected edge of the incidence graph is counted once. -/
def pointsOn (ℓ : Line) : List Point := (P.filter fun p => onLine p ℓ).sort

private theorem mem_pointsOn {ℓ : Line} {p : Point} :
    p ∈ pointsOn P onLine ℓ ↔ p ∈ P ∧ onLine p ℓ := by
  simp [pointsOn]

private theorem pointsOn_nodup (ℓ : Line) : (pointsOn P onLine ℓ).Nodup :=
  Finset.sort_nodup _ _

def incidenceList (lines : List Line) : List (Point × Line) :=
  lines.flatMap fun ℓ => (pointsOn P onLine ℓ).map fun p => (p, ℓ)

private theorem incidenceList_nodup {lines : List Line} (hlines : lines.Nodup) :
    (incidenceList P onLine lines).Nodup := by
  induction lines with
  | nil => simp [incidenceList]
  | cons ℓ rest ih =>
    obtain ⟨hℓ, hrest⟩ := List.nodup_cons.mp hlines
    rw [incidenceList, List.flatMap_cons, List.nodup_append]
    refine ⟨List.pairwise_map.mpr ((pointsOn_nodup P onLine ℓ).imp
      (fun hne he => hne (congrArg Prod.fst he))), ih hrest, ?_⟩
    intro x hx y hy hxy
    subst y
    obtain ⟨p, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨m, hm, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨q, _, heq⟩ := List.mem_map.mp hy
    have hmℓ : m = ℓ := congrArg Prod.snd heq
    exact hℓ (hmℓ ▸ hm)

private theorem incidenceList_toFinset [DecidableEq Line] :
    (incidenceList P onLine L.toList).toFinset =
      (P.product L).filter (fun x => onLine x.1 x.2) := by
  ext ⟨p, ℓ⟩
  simp [incidenceList, List.mem_flatMap, List.mem_map, mem_pointsOn, and_assoc,
    and_left_comm, and_comm]

def orderedEdges : List (Point × Point) :=
  (L.toList.map (pointsOn P onLine)).flatMap fun points => points.zip (points.drop 1)

private theorem orderedEdges_nodup
    (hmeets : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m →
      ∀ p q, onLine p ℓ → onLine q ℓ → onLine p m → onLine q m → p = q) :
    (orderedEdges P L onLine).Nodup := by
  apply allConsecutivePairs_nodup
  · intro points hp
    obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hp
    exact pointsOn_nodup P onLine ℓ
  · rw [List.pairwise_map]
    apply L.nodup_toList.imp_of_mem
    intro ℓ m hℓ hm hne p q hp hq hp' hq'
    exact hmeets ℓ (Finset.mem_toList.mp hℓ) m (Finset.mem_toList.mp hm) hne p q
      ((mem_pointsOn P onLine).mp hp).2 ((mem_pointsOn P onLine).mp hq).2
      ((mem_pointsOn P onLine).mp hp').2 ((mem_pointsOn P onLine).mp hq').2

private theorem orderedEdges_lt {p q : Point} (h : (p, q) ∈ orderedEdges P L onLine) :
    p < q := by
  obtain ⟨points, hpoints, hpair⟩ := List.mem_flatMap.mp h
  obtain ⟨ℓ, _, rfl⟩ := List.mem_map.mp hpoints
  exact consecutivePairs_ordered (Finset.sortedLT_sort _).pairwise hpair

def unorderedEdges : Finset (Sym2 Point) :=
  (orderedEdges P L onLine).toFinset.image fun pq => s(pq.1, pq.2)

/-- The graph joining consecutive vertices of every line. -/
def incidenceGraph : SimpleGraph Point :=
  SimpleGraph.fromEdgeSet (unorderedEdges P L onLine : Set (Sym2 Point))

theorem incidenceGraph_adj_ordered {p q : Point} (hpq : p < q)
    (hadj : (incidenceGraph P L onLine).Adj p q) :
    ∃ ℓ ∈ L, (p, q) ∈ (pointsOn P onLine ℓ).zip ((pointsOn P onLine ℓ).drop 1) := by
  rw [incidenceGraph, SimpleGraph.fromEdgeSet_adj] at hadj
  have hedge := hadj.1
  obtain ⟨⟨a, b⟩, hab, he⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hedge)
  have hab' := List.mem_toFinset.mp hab
  have hordered : (p, q) ∈ orderedEdges P L onLine := by
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hab'
    · exact (lt_asymm hpq (orderedEdges_lt P L onLine hab')).elim
  obtain ⟨points, hpoints, hpair⟩ := List.mem_flatMap.mp hordered
  obtain ⟨ℓ, hℓ, rfl⟩ := List.mem_map.mp hpoints
  exact ⟨ℓ, Finset.mem_toList.mp hℓ, hpair⟩

private theorem incidenceGraph_edgeSet :
    (incidenceGraph P L onLine).edgeSet = unorderedEdges P L onLine := by
  rw [incidenceGraph, SimpleGraph.edgeSet_fromEdgeSet]
  ext edge
  change (edge ∈ (unorderedEdges P L onLine : Set (Sym2 Point)) ∧ edge ∉ Sym2.diagSet) ↔ _
  refine ⟨And.left, fun hedge => ⟨hedge, ?_⟩⟩
  intro hdiag
  obtain ⟨⟨p, q⟩, hpq, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hedge)
  exact (ne_of_lt (orderedEdges_lt P L onLine (List.mem_toFinset.mp hpq)))
    (Sym2.mk_isDiag_iff.mp hdiag)

/-- If distinct lines of `L` share at most one point of the ambient point type (`hmeets`), the
number of incidences between `P` and `L` is at most the number of edges of the incidence graph
(consecutive points of `P` on each line) plus the number of lines. Without `hmeets` the bound
fails: for the ordered points `0 < 1 < 2` and two lines incident to `{0, 1}` and to `{0, 1, 2}`
there are five incidences but only two edges and two lines. -/
theorem incidence_card_le_edge_card_add [Fintype Point]
    (hmeets : ∀ ℓ ∈ L, ∀ m ∈ L, ℓ ≠ m →
      ∀ p q, onLine p ℓ → onLine q ℓ → onLine p m → onLine q m → p = q)
    [DecidableRel (incidenceGraph P L onLine).Adj] :
    ((P.product L).filter (fun x => onLine x.1 x.2)).card ≤
      (incidenceGraph P L onLine).edgeFinset.card + L.card := by
  classical
  have hedge : (incidenceGraph P L onLine).edgeFinset = unorderedEdges P L onLine := by
    apply Finset.coe_injective
    rw [SimpleGraph.coe_edgeFinset, incidenceGraph_edgeSet]
  have himage : (unorderedEdges P L onLine).card = (orderedEdges P L onLine).length := by
    rw [unorderedEdges, Finset.card_image_of_injOn,
      List.toFinset_card_of_nodup (orderedEdges_nodup P L onLine hmeets)]
    rintro ⟨p, q⟩ hpq ⟨r, t⟩ hrt he
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact (lt_asymm
        (orderedEdges_lt P L onLine (List.mem_toFinset.mp hpq))
        (orderedEdges_lt P L onLine (List.mem_toFinset.mp hrt))).elim
  rw [← incidenceList_toFinset, List.toFinset_card_of_nodup
    (incidenceList_nodup P onLine L.nodup_toList), hedge, himage, ← Finset.length_toList]
  have hcount := incidences_le_consecutivePairs_add_lines (L.toList.map (pointsOn P onLine))
  simpa [incidenceList, orderedEdges, List.length_flatMap, List.length_flatten,
    List.map_map, Function.comp_def] using hcount

end

section Affine

variable {k V : Type*} [DivisionRing k] [AddCommGroup V] [Module k V]

open Classical in
/-- For a finite set `P` of points of an affine space and a finite family `L` of lines spanned by
pairs of points, the number of incidences is at most the number of edges of the incidence graph
on `P` (consecutive points of `P` on each line, for a fixed linear order on `P`) plus the number
of lines. The intersection hypothesis of the abstract bound holds because two distinct such lines
share at most one point (`line_eq_of_two_points`); the ambient space need not be finite. -/
theorem affine_incidence_card_le_edge_card_add
    (P : Finset V) (L : Finset (AffineSubspace k V)) [LinearOrder ↥P]
    (hline : ∀ ℓ ∈ L, ∃ a b : V, ℓ = affineSpan k ({a, b} : Set V)) :
    ((P.product L).filter (fun x => x.1 ∈ x.2)).card ≤
      (incidenceGraph Finset.univ L (fun (p : ↥P) ℓ => (p : V) ∈ ℓ)).edgeFinset.card +
        L.card := by
  classical
  let onLine (p : ↥P) (ℓ : AffineSubspace k V) := (p : V) ∈ ℓ
  let fromSubtype := (Finset.univ.product L).filter (fun x => onLine x.1 x.2)
  let incidences := (P.product L).filter (fun x => x.1 ∈ x.2)
  have hcard : fromSubtype.card = incidences.card := by
    apply Finset.card_bij (fun x _ => ((x.1 : V), x.2))
    · rintro ⟨p, ℓ⟩ h
      simpa [fromSubtype, incidences, onLine, p.property] using h
    · rintro ⟨p, ℓ⟩ _ ⟨q, m⟩ _ he
      exact Prod.ext (Subtype.ext (congrArg Prod.fst he))
        (congrArg (fun x : V × AffineSubspace k V => x.2) he)
    · rintro ⟨p, ℓ⟩ h
      have h' : (p ∈ P ∧ ℓ ∈ L) ∧ p ∈ ℓ := by simpa [incidences] using h
      refine ⟨(⟨p, h'.1.1⟩, ℓ), ?_, rfl⟩
      simpa [fromSubtype, onLine] using And.intro h'.1.2 h'.2
  change incidences.card ≤ (incidenceGraph Finset.univ L onLine).edgeFinset.card + L.card
  rw [← hcard]
  apply incidence_card_le_edge_card_add Finset.univ L onLine
  intro ℓ hℓ m hm hne p q hp hq hp' hq'
  by_contra hpq
  exact hne (line_eq_of_two_points (hline ℓ hℓ) (hline m hm) hp hq hp' hq'
    (fun he => hpq (Subtype.ext he)))

end Affine

end IncidenceAlgebra


end

end

end MathlibExt.Geometry.SzemerediTrotter

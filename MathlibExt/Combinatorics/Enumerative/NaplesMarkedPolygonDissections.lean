/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Data.Fintype.Prod
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesBinaryTrees
import MathlibExt.Combinatorics.Enumerative.ColoredPolygonDissectionComposition
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Descending strictly Naples parking functions and marked polygon dissections

The vertices of a face beneath a chord are its endpoints and those intermediate vertices
not cut off by a smaller chord. Distinguishing an edge of that face gives one choice per
vertex. We count the distinguished faces by marking a single part in the colored polygon
composition formula; the resulting binomial coefficient agrees with the binary-forest count.

Source: Carvalho, Harris, Rojas Kirby, Tripeny and Vindas Meléndez, *Enumerating k-Naples
Parking Functions through Catalan Objects*, INTEGERS 24 (2024), A44, Section 5, Proposition 6,
p. 16, <https://math.colgate.edu/~integers/y44/y44.pdf#page=16>.
-/

namespace MetaMathlibExt
@[expose] public section

/-- **Edges of an inscribed polygon.** Let $R$ be a set of vertices of the convex $s$-gon with
vertices $0, 1, \dots, s - 1$. The edges of the polygon with vertex set $R$ are the pairs
$(a, b)$ of elements of $R$ with $a < b$ such that either no element of $R$ lies strictly
between $a$ and $b$, or $a$ is the least and $b$ the greatest element of $R$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 6 (Theorem 6.3). -/
public def inscribedPolygonEdges {s : ℕ} (R : Finset (Fin s)) : Finset (Fin s × Fin s) :=
  (R ×ˢ R).filter fun e => e.1 < e.2 ∧
    ((∀ c ∈ R, ¬ (e.1 < c ∧ c < e.2)) ∨ ∀ c ∈ R, e.1 ≤ c ∧ c ≤ e.2)

/-- **$r$-in-$s$ dissection.** Let $D$ be a set of pairs $(a, b)$ of vertices of the convex
$s$-gon with vertices $0, 1, \dots, s - 1$, and let $R$ be a set of its vertices. Then $D$ is
an $r$-in-$s$ dissection with inner polygon $R$ when all of the following hold: the number of
elements of $D$ plus $r$ equals $s$, and $R$ has $r$ elements; every $(a, b) \in D$ is a
diagonal, that is, $a + 2 \le b$ and $(a, b) \ne (0, s - 1)$; no $(a, b)$ and $(c, d)$ in $D$
cross, that is, $a < c < b < d$ never holds; every edge of the polygon with vertex set $R$ is a
side of the $s$-gon, $(a, a + 1)$ or $(0, s - 1)$, or lies in $D$; and every element of $D$
with both endpoints in $R$ is an edge of the polygon with vertex set $R$.

The remaining $s - r$ faces of such a dissection are triangles.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 6 (Definition 6.1). -/
public def IsInnerPolygonDissection (s r : ℕ) (D : Finset (Fin s × Fin s))
    (R : Finset (Fin s)) : Prop :=
  D.card + r = s ∧ R.card = r ∧
    (∀ e ∈ D, e.1.val + 2 ≤ e.2.val ∧ ¬ (e.1.val = 0 ∧ e.2.val + 1 = s)) ∧
    (∀ e ∈ D, ∀ f ∈ D, ¬ (e.1 < f.1 ∧ f.1 < e.2 ∧ e.2 < f.2)) ∧
    (∀ e ∈ inscribedPolygonEdges R,
      e.2.val = e.1.val + 1 ∨ (e.1.val = 0 ∧ e.2.val + 1 = s) ∨ e ∈ D) ∧
    ∀ e ∈ D, e.1 ∈ R → e.2 ∈ R → e ∈ inscribedPolygonEdges R

public instance (s r : ℕ) (D : Finset (Fin s × Fin s)) (R : Finset (Fin s)) :
    Decidable (IsInnerPolygonDissection s r D R) := by
  unfold IsInnerPolygonDissection
  exact @instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
    (@instDecidableAnd _ _ inferInstance (@instDecidableAnd _ _ inferInstance
      (@instDecidableAnd _ _ inferInstance inferInstance))))

end
namespace MarkedPolygon
open Finset

private abbrev Chord := ℕ × ℕ

private def gap (R : Finset ℕ) (a b : ℕ) := ∀ v ∈ R, ¬ (a < v ∧ v < b)

private def hull (R : Finset ℕ) (a b : ℕ) := ∀ v ∈ R, a ≤ v ∧ v ≤ b

private def edge (R : Finset ℕ) (e : Chord) :=
  e.1 ∈ R ∧ e.2 ∈ R ∧ e.1 < e.2 ∧ (gap R e.1 e.2 ∨ hull R e.1 e.2)

private def cell (E : Finset Chord) (R : Finset ℕ) :=
  (∀ e, edge R e → e.2 = e.1 + 1 ∨ e ∈ E) ∧
    ∀ e ∈ E, e.1 ∈ R → e.2 ∈ R → edge R e

private def face (E : Finset Chord) (p : Chord) := (Icc p.1 p.2).filter fun v =>
  ∀ f ∈ E, f ≠ p → ¬ (p.1 ≤ f.1 ∧ f.1 < v ∧ v < f.2 ∧ f.2 ≤ p.2)

private lemma on_face {E p v} : v ∈ face E p ↔
    (p.1 ≤ v ∧ v ≤ p.2) ∧ ∀ f ∈ E, f ≠ p → ¬ (p.1 ≤ f.1 ∧ f.1 < v ∧ v < f.2 ∧ f.2 ≤ p.2) := by
  simp [face]

private lemma ends {E : Finset Chord} {p : Chord} (h : p.1 ≤ p.2) :
    p.1 ∈ face E p ∧ p.2 ∈ face E p := by
  constructor <;> apply on_face.mpr <;> refine ⟨⟨by omega, by omega⟩, ?_⟩ <;> intros <;> omega

-- The two consecutive vertices straddling a missing vertex.

private lemma bracket {R : Finset ℕ} {v a b : ℕ} (ha : a ∈ R) (hb : b ∈ R)
    (av : a < v) (vb : v < b) (hv : v ∉ R) :
    ∃ x ∈ R, ∃ y ∈ R, x < v ∧ v < y ∧ gap R x y := by
  let L := R.filter (· < v); let U := R.filter (v < ·)
  have l : L.Nonempty := ⟨a, mem_filter.mpr ⟨ha, av⟩⟩
  have u : U.Nonempty := ⟨b, mem_filter.mpr ⟨hb, vb⟩⟩
  obtain ⟨xl, xv⟩ := mem_filter.mp (L.max'_mem l)
  obtain ⟨yu, vy⟩ := mem_filter.mp (U.min'_mem u)
  refine ⟨_, xl, _, yu, xv, vy, fun z hz h => ?_⟩
  rcases lt_trichotomy z v with h' | rfl | h'
  · exact (L.le_max' _ (mem_filter.mpr ⟨hz, h'⟩)).not_gt h.1
  · exact hv hz
  · exact (U.min'_le _ (mem_filter.mpr ⟨hz, h'⟩)).not_gt h.2

-- Every abstract cell is the face immediately below its extreme chord. A chord cutting
-- off a cell vertex must start and end at cell vertices: otherwise it crosses a cell edge.

private lemma cell_eq_face {E : Finset Chord} (nc : IsNoncrossingDiagonalSet E)
    {R : Finset ℕ} {p : Chord} (lo : p.1 ∈ R) (hi : p.2 ∈ R) (extreme : hull R p.1 p.2)
    (mid : ∃ v ∈ R, p.1 < v ∧ v < p.2) (cellR : cell E R) : R = face E p := by
  ext v; constructor
  · intro hv; refine on_face.mpr ⟨extreme v hv, ?_⟩
    intro f hf ne ⟨le, fv, vf, ge⟩
    have left : f.1 ∈ R := by
      by_contra no
      have hlt : p.1 < f.1 := lt_of_le_of_ne le (fun h => no (h ▸ lo))
      obtain ⟨x, hx, y, hy, xf, fy, g⟩ := bracket lo hv hlt fv no
      have yv : y ≤ v := by by_contra! bad; exact g v hv ⟨by omega, bad⟩
      rcases cellR.1 (x, y) ⟨hx, hy, by omega, Or.inl g⟩ with h | h
      · change y = x + 1 at h; omega
      · exact nc _ h _ hf ⟨xf, fy, by omega⟩
    have right : f.2 ∈ R := by
      by_contra no
      have hlt : f.2 < p.2 := lt_of_le_of_ne ge (fun h => no (h ▸ hi))
      obtain ⟨x, hx, y, hy, xf, fy, g⟩ := bracket hv hi vf hlt no
      have vx : v ≤ x := by by_contra! bad; exact g v hv ⟨bad, by omega⟩
      rcases cellR.1 (x, y) ⟨hx, hy, by omega, Or.inl g⟩ with h | h
      · change y = x + 1 at h; omega
      · exact nc _ hf _ h ⟨by omega, xf, fy⟩
    rcases (cellR.2 f hf left right).2.2.2 with g | h
    · exact g v hv ⟨fv, vf⟩
    · exact ne (Prod.ext (by have := h _ lo; omega) (by have := h _ hi; omega))
  · intro hv; by_contra no
    obtain ⟨bd, ex⟩ := on_face.mp hv
    have av : p.1 < v := lt_of_le_of_ne bd.1 (fun h => no (h ▸ lo))
    have vb : v < p.2 := lt_of_le_of_ne bd.2 (fun h => no (h ▸ hi))
    obtain ⟨x, hx, y, hy, xv, vy, g⟩ := bracket lo hi av vb no
    rcases cellR.1 (x, y) ⟨hx, hy, by omega, Or.inl g⟩ with h | h
    · change y = x + 1 at h; omega
    · apply ex (x, y) h _ ⟨(extreme x hx).1, xv, vy, (extreme y hy).2⟩
      rintro rfl; obtain ⟨z, hz, zl, zr⟩ := mid; exact g z hz ⟨zl, zr⟩

-- Between consecutive exposed vertices the boundary is either an outer side or the
-- longest proper chord starting at the first vertex.

private lemma face_cell {E : Finset Chord} {p : Chord} (hp : p ∈ E)
    (spans : ∀ f ∈ E, f.1 < f.2) (nc : IsNoncrossingDiagonalSet E) : cell E (face E p) := by
  let R := face E p
  have pp := spans p hp
  have en := ends (E := E) pp.le
  constructor
  · rintro ⟨a, b⟩ ⟨ha, hb, ab, g | out⟩
    · change b = a + 1 ∨ (a, b) ∈ E
      by_cases unit : b = a + 1
      · exact Or.inl unit
      right
      have da := on_face.mp ha; have db := on_face.mp hb
      have gone : a + 1 ∉ R := fun h => g _ h ⟨by omega, by omega⟩
      have covered : ∃ f ∈ E, f ≠ p ∧ p.1 ≤ f.1 ∧ f.1 < a + 1 ∧ a + 1 < f.2 ∧ f.2 ≤ p.2 := by
        by_contra! no
        apply gone; exact on_face.mpr ⟨⟨by omega, by omega⟩, fun f hf hn h =>
          (no f hf hn h.1 h.2.1 h.2.2.1).not_ge h.2.2.2⟩
      obtain ⟨f, hf, fn, pl, fa, af, fr⟩ := covered
      have eq : f.1 = a := by by_contra! bad; exact da.2 f hf fn ⟨pl, by omega, by omega, fr⟩
      let T := (E.filter (fun f => f.1 = a ∧ f ≠ p ∧ f.2 ≤ p.2)).image Prod.snd
      have ne : T.Nonempty := ⟨_, mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, eq, fn, fr⟩, rfl⟩⟩
      let t := T.max' ne
      obtain ⟨⟨u, v⟩, hv, ev⟩ := mem_image.mp (T.max'_mem ne)
      obtain ⟨edgeT, ua, vn, vr⟩ := mem_filter.mp hv
      change u = a at ua; change v = t at ev; subst u; subst v
      have aft := T.le_max' _ (mem_image.mpr ⟨f, mem_filter.mpr ⟨hf, eq, fn, fr⟩, rfl⟩)
      change f.2 ≤ t at aft
      have atR : t ∈ R := by
        refine on_face.mpr ⟨⟨by omega, vr⟩, ?_⟩
        rintro z hz zn ⟨pl', zt, tz, zr⟩
        rcases lt_trichotomy z.1 a with za | za | za
        · exact da.2 z hz zn ⟨pl', za, by omega, zr⟩
        · have bound := T.le_max' _ (mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, za, zn, zr⟩, rfl⟩)
          exact (show z.2 ≤ t from bound).not_gt tz
        · exact nc _ edgeT _ hz ⟨za, zt, tz⟩
      have tb : t ≤ b := by by_contra! bad; exact db.2 (a, t) edgeT vn ⟨da.1.1, ab, bad, vr⟩
      have eqb : t = b := by by_contra! h; exact g t atR ⟨by omega, by omega⟩
      simpa [eqb] using edgeT
    · right; have da := on_face.mp ha; have db := on_face.mp hb
      have e1 := out _ en.1; have e2 := out _ en.2
      exact (show (a, b) = p from Prod.ext (by omega) (by omega)) ▸ hp
  · intro f hf h1 h2
    refine ⟨h1, h2, spans f hf, ?_⟩
    by_cases eq : f = p
    · subst f; exact Or.inr fun x hx => (on_face.mp hx).1
    · exact Or.inl fun x hx h => (on_face.mp hx).2 f hf eq
        ⟨(on_face.mp h1).1.1, h.1, h.2, (on_face.mp h2).1.2⟩

private def rawPair {s : ℕ} (e : Fin s × Fin s) : Chord := (e.1.val, e.2.val)

private lemma raw_inj {s : ℕ} : Function.Injective (@rawPair s) := fun _ _ h =>
  Prod.ext (Fin.ext (Prod.mk.inj h).1) (Fin.ext (Prod.mk.inj h).2)

private abbrev verts {s : ℕ} (R : Finset (Fin s)) := R.image Fin.val

private def bounded (s : ℕ) (V : Finset ℕ) := univ.filter fun x : Fin s => x.val ∈ V

private lemma val_mem {s} {R : Finset (Fin s)} (x : Fin s) : x.val ∈ verts R ↔ x ∈ R :=
  ⟨fun h => by obtain ⟨y, hy, eq⟩ := mem_image.mp h; exact Fin.ext eq ▸ hy, mem_image_of_mem _⟩

private lemma bounded_verts {s} (R : Finset (Fin s)) : bounded s (verts R) = R := by
  ext x; simp only [bounded, mem_filter, mem_univ, true_and, val_mem]

private lemma verts_bounded {s} {V : Finset ℕ} (h : ∀ x ∈ V, x < s) : verts (bounded s V) = V := by
  ext x; constructor
  · intro hx; obtain ⟨u, hu, rfl⟩ := mem_image.mp hx; exact (mem_filter.mp hu).2
  · intro hx; exact mem_image.mpr ⟨⟨x, h x hx⟩, mem_filter.mpr ⟨mem_univ _, hx⟩, rfl⟩

private lemma edge_iff {s} (R : Finset (Fin s)) (e : Fin s × Fin s) :
    e ∈ inscribedPolygonEdges R ↔ edge (verts R) (rawPair e) := by
  simp only [inscribedPolygonEdges, mem_filter, mem_product, edge, gap, hull, rawPair, val_mem,
    forall_mem_image, Fin.lt_def, Fin.le_def]
  tauto

-- The lower endpoint identifies an inner edge, except for the closing edge, which is
-- assigned to the greatest vertex. There are at least three vertices, so these cases
-- cannot name the same edge.

private lemma edge_count {s : ℕ} (R : Finset (Fin s)) (h : 3 ≤ R.card) :
    (inscribedPolygonEdges R).card = R.card := by
  classical
  have ne := card_pos.mp (show 0 < R.card by omega)
  let a := R.min' ne; let b := R.max' ne
  have ha : a ∈ R := min'_mem ..; have hb : b ∈ R := max'_mem ..
  have lo (x) (hx : x ∈ R) : a ≤ x := R.min'_le x hx
  have hi (x) (hx : x ∈ R) : x ≤ b := R.le_max' x hx
  have mid : ∃ z ∈ R, a < z ∧ z < b := by
    by_contra! no
    have sub : R ⊆ {a, b} := by
      intro x hx; have := lo x hx; have := hi x hx; have := no x hx
      simp only [mem_insert, mem_singleton]; omega
    have le := card_le_card sub; have := card_insert_le a ({b} : Finset _)
    simp only [card_singleton] at *; omega
  -- Only vertices strictly below the maximum need a successor.
  let next (x : Fin s) := (R.filter (x < ·)).min'
  let out (x : Fin s) := if hx : x < b then
      (x, next x ⟨b, mem_filter.mpr ⟨hb, hx⟩⟩) else (a, b)
  have spec (x) (lt : x < b) : (out x).1 = x ∧ (out x).2 ∈ R ∧ x < (out x).2 ∧
      ∀ z ∈ R, x < z → (out x).2 ≤ z := by
    rw [show out x = (x, next x ⟨b, mem_filter.mpr ⟨hb, lt⟩⟩) by simp [out, lt]]
    have m := mem_filter.mp ((R.filter (x < ·)).min'_mem ⟨b, mem_filter.mpr ⟨hb, lt⟩⟩)
    exact ⟨rfl, m.1, m.2, fun z hz xz => min'_le _ _ (mem_filter.mpr ⟨hz, xz⟩)⟩
  have wb : out b = (a, b) := by simp [out]
  let label (e : Fin s × Fin s) := if e = (a, b) then b else e.1
  have inv (x) (hx : x ∈ R) : label (out x) = x := by
    rcases lt_or_eq_of_le (hi _ hx) with lt | rfl
    · obtain ⟨eq, _, _, min⟩ := spec x lt
      have diff : out x ≠ (a, b) := by
        intro bad; obtain ⟨z, hz, az, zb⟩ := mid
        rw [bad] at eq min; exact zb.not_ge (min z hz (eq ▸ az))
      simpa [label, diff] using eq
    · simp [label, wb]
  symm; apply card_bij (fun x _ => out x)
  · intro x hx; simp only [inscribedPolygonEdges, mem_filter, mem_product]
    rcases lt_or_eq_of_le (hi _ hx) with lt | rfl
    · obtain ⟨eq, mem, la, mi⟩ := spec x lt
      rw [eq]; exact ⟨⟨hx, mem⟩, la, Or.inl fun z hz bad => bad.2.not_ge (mi z hz bad.1)⟩
    · rw [wb]; obtain ⟨z, _, az, zb⟩ := mid
      exact ⟨⟨ha, hb⟩, az.trans zb, Or.inr fun y hy => ⟨lo _ hy, hi _ hy⟩⟩
  · intro x hx y hy eq; exact (inv x hx).symm.trans ((congrArg label eq).trans (inv y hy))
  · rintro ⟨x, y⟩ he
    simp only [inscribedPolygonEdges, mem_filter, mem_product] at he
    obtain ⟨⟨hx, hy⟩, xy, g | ex⟩ := he
    · have lt := xy.trans_le (hi _ hy); obtain ⟨eq, mem, la, mi⟩ := spec x lt
      exact ⟨x, hx, Prod.ext eq (le_antisymm (mi _ hy xy)
        (le_of_not_gt fun bad => g _ mem ⟨la, bad⟩))⟩
    · exact ⟨b, hb, wb.trans (Prod.ext (le_antisymm (lo _ hx) (ex a ha).1)
        (le_antisymm (ex b hb).2 (hi _ hy)))⟩

-- The root side is treated as a chord only for indexing faces.

private abbrev Family (n q : ℕ) := (polygonDiagonals n).powerset.filter fun D =>
  IsNoncrossingDiagonalSet D ∧ D.card + 1 = q

private abbrev closure (n : ℕ) (D : Finset Chord) := insert (0, n + 1) D

private lemma chord_ok {n : ℕ} {f : Chord} : f ∈ polygonDiagonals n ↔
    f.1 + 2 ≤ f.2 ∧ f.2 ≤ n + 1 ∧ f ≠ (0, n + 1) := by
  rcases f with ⟨x, y⟩; simp [polygonDiagonals, Prod.mk.injEq]; omega

private lemma closed_ok {n q D} (h : D ∈ Family n q) :
    IsNoncrossingDiagonalSet (closure n D) ∧ ∀ f ∈ closure n D, f.1 < f.2 ∧ f.2 ≤ n + 1 := by
  obtain ⟨hs, hc, _⟩ := mem_filter.mp h
  have b (f) (hf : f ∈ D) := chord_ok.mp (mem_powerset.mp hs hf)
  constructor
  · intro e he f hf; rcases mem_insert.mp he with rfl | he <;> rcases mem_insert.mp hf with rfl | hf
    · simp
    · exact fun bad => (b _ hf).2.1.not_gt bad.2.2
    · simp
    · exact hc e he f hf
  · intro f hf; rcases mem_insert.mp hf with rfl | hf
    · simp
    · have := b _ hf; omega

private lemma face_size {n q D} (hd : D ∈ Family n q) {p} (hp : p ∈ closure n D) :
    (face (closure n D) p).card = dissectionFaceSize D p := by
  have b := (closed_ok hd).2 p hp
  let T := (Ioo p.1 p.2).filter fun v =>
    ∀ f ∈ D, f ≠ p → ¬ (p.1 ≤ f.1 ∧ f.1 < v ∧ v < f.2 ∧ f.2 ≤ p.2)
  have seteq : face (closure n D) p = insert p.1 (insert p.2 T) := by
    ext v; simp only [on_face, closure, T, mem_insert, mem_filter, mem_Ioo]
    by_cases l : v = p.1 <;> by_cases r : v = p.2
    all_goals simp_all only [or_true, true_or, ne_eq]
    all_goals first | omega | (constructor <;> intro H <;> grind [Prod.ext_iff])
  have ml : p.1 ∉ T := by simp [T]
  have mr : p.2 ∉ T := by simp [T]
  rw [seteq, card_insert_of_notMem (by simpa using And.intro b.1.ne ml), card_insert_of_notMem mr]
  change T.card + 1 + 1 = 2 + T.card; omega

private lemma center_vertex {V : Finset ℕ} (sz : 3 ≤ V.card) {a b : ℕ} (h : hull V a b) :
    ∃ z ∈ V, a < z ∧ z < b := by
  by_contra! no
  have sub : V ⊆ {a, b} := by
    intro z hz; have := h z hz; have := no z hz; simp only [mem_insert, mem_singleton]; omega
  have le := card_le_card sub; have := card_insert_le a ({b} : Finset _)
  simp only [card_singleton] at *; omega

open Classical in
private lemma faces_count (n q r : ℕ) (hr : 3 ≤ r) {D : Finset Chord} (hd : D ∈ Family n q) :
    ((closure n D).filter fun p => dissectionFaceSize D p = r).card =
      ((univ : Finset (Finset (Fin (n + 2)) )).filter fun (R : Finset (Fin (n + 2))) => R.card = r ∧
        cell (closure n D) (verts R)).card := by
  classical
  let E := closure n D
  obtain ⟨nc, spans⟩ := closed_ok hd
  have bounded_face {p} (hp : p ∈ E) : verts (bounded (n + 2) (face E p)) = face E p :=
    verts_bounded fun x hx => by have := (on_face.mp hx).1; have := (spans p hp).2; omega
  apply card_bij (fun p _ => bounded (n + 2) (face E p))
  · intro p hp; obtain ⟨pm, sz⟩ := mem_filter.mp hp
    refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
    · exact (card_image_of_injective _ Fin.val_injective).symm.trans
        ((congrArg Finset.card (bounded_face pm)).trans ((face_size hd pm).trans sz))
    · rw [bounded_face pm]; exact face_cell pm (fun e h => (spans e h).1) nc
  · intro p hp t ht eq
    have pm := (mem_filter.mp hp).1; have tm := (mem_filter.mp ht).1
    have eqF := congrArg verts eq; rw [bounded_face pm, bounded_face tm] at eqF
    have pe := ends (E := E) (spans p pm).1.le; have te := ends (E := E) (spans t tm).1.le
    apply Prod.ext
    · exact le_antisymm (on_face.mp (eqF.symm ▸ te.1)).1.1 (on_face.mp (eqF ▸ pe.1)).1.1
    · exact le_antisymm (on_face.mp (eqF ▸ pe.2)).1.2 (on_face.mp (eqF.symm ▸ te.2)).1.2
  · intro R hR; obtain ⟨sz, cl⟩ := (mem_filter.mp hR).2
    let V := verts R
    have card : V.card = r := (card_image_of_injective _ Fin.val_injective).trans sz
    have ne : V.Nonempty := card_pos.mp (by omega)
    let p : Chord := (V.min' ne, V.max' ne)
    have ha : p.1 ∈ V := V.min'_mem ne; have hb : p.2 ∈ V := V.max'_mem ne
    have extre : hull V p.1 p.2 := fun z hz => ⟨V.min'_le _ hz, V.le_max' _ hz⟩
    have middle := center_vertex (V := V) (by omega) extre
    obtain ⟨v, vv, av, vb⟩ := middle
    have ep : edge V p := ⟨ha, hb, av.trans vb, Or.inr extre⟩
    have pm : p ∈ E := (cl.1 p ep).resolve_left (by omega)
    have EF : V = face E p := cell_eq_face nc ha hb extre ⟨v, vv, av, vb⟩ cl
    refine ⟨p, mem_filter.mpr ⟨pm, ?_⟩, ?_⟩
    · rw [← face_size hd pm]; exact (congrArg Finset.card EF).symm.trans card
    · rw [← EF]; exact bounded_verts R

private lemma raw_mem {s} {D : Finset (Fin s × Fin s)} {p : Fin s × Fin s} :
    rawPair p ∈ D.image rawPair ↔ p ∈ D := by
  constructor
  · intro h; obtain ⟨t, ht, e⟩ := mem_image.mp h; exact raw_inj e ▸ ht
  · exact mem_image_of_mem _

private lemma region_iff (n r q : ℕ) (eqn : q + r = n + 3)
    (D : Finset (Fin (n + 2) × Fin (n + 2))) (R : Finset (Fin (n + 2))) :
    IsInnerPolygonDissection (n + 2) r D R ↔
      D.image rawPair ∈ Family n q ∧ R.card = r ∧ cell (closure n (D.image rawPair)) (verts R) := by
  let S := D.image rawPair
  let E := closure n S
  have sz : S.card = D.card := card_image_of_injective _ raw_inj
  constructor
  · rintro ⟨cnt, rc, diag, nc, bnd, inside⟩
    have sub : S ⊆ polygonDiagonals n := by
      intro p hp; obtain ⟨⟨x, y⟩, he, rfl⟩ := mem_image.mp hp
      have h := diag _ he; apply chord_ok.mpr
      exact ⟨h.1, by change y.val ≤ n + 1; omega, fun eq => h.2 (by
        obtain ⟨e1, e2⟩ := Prod.mk.inj eq
        change x.val = 0 at e1; change y.val = n + 1 at e2
        exact ⟨e1, by change y.val + 1 = n + 2; omega⟩)⟩
    have ns : IsNoncrossingDiagonalSet S := by
      intro e he f hf; obtain ⟨x, hx, rfl⟩ := mem_image.mp he
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hf
      exact nc _ hx _ hy
    refine ⟨mem_filter.mpr ⟨mem_powerset.mpr sub, ns, by change S.card + 1 = q; omega⟩, rc, ?_, ?_⟩
    · rintro ⟨a, b⟩ he
      obtain ⟨x, hx, ex⟩ := mem_image.mp he.1; obtain ⟨y, hy, ey⟩ := mem_image.mp he.2.1
      change x.val = a at ex; change y.val = b at ey; subst a; subst b
      rcases bnd (x, y) ((edge_iff ..).mpr he) with h | ⟨xz, yn⟩ | hp
      · exact Or.inl h
      · right; apply mem_insert.mpr; left
        exact Prod.ext xz (by change y.val + 1 = n + 2 at yn; omega)
      · exact Or.inr (mem_insert_of_mem (mem_image_of_mem _ hp))
    · intro e he; rcases mem_insert.mp he with rfl | he
      · intro h0 hlast; refine ⟨h0, hlast, by simp, Or.inr ?_⟩
        intro u hu; obtain ⟨x, hx, rfl⟩ := mem_image.mp hu
        exact ⟨Nat.zero_le _, by change x.val ≤ n + 1; omega⟩
      · obtain ⟨⟨x, y⟩, hx, rfl⟩ := mem_image.mp he; intro h1 h2
        exact (edge_iff R (x, y)).mp (inside _ hx ((val_mem x).mp h1) ((val_mem y).mp h2))
  · rintro ⟨hd, rc, cl⟩; obtain ⟨hs, ns, cnt⟩ := mem_filter.mp hd
    refine ⟨by change S.card + 1 = q at cnt; omega, rc, ?_, ?_, ?_, ?_⟩
    · intro e he; have h := chord_ok.mp (mem_powerset.mp hs (mem_image_of_mem rawPair he))
      refine ⟨h.1, fun ⟨h1, h2⟩ => h.2.2 (Prod.ext h1 (by change e.2.val = n + 1; omega))⟩
    · intro e he f hf; exact ns _ (mem_image_of_mem _ he) _ (mem_image_of_mem _ hf)
    · intro e he; rcases cl.1 (rawPair e) ((edge_iff R e).mp he) with unit | mem
      · exact Or.inl unit
      · rcases mem_insert.mp mem with eq | m
        · obtain ⟨h1, h2⟩ := Prod.mk.inj eq
          exact Or.inr (Or.inl ⟨h1, by change e.2.val = n + 1 at h2; omega⟩)
        · exact Or.inr (Or.inr (raw_mem.mp m))
    · intro e he h1 h2; exact (edge_iff R e).mpr (cl.2 _ (mem_insert_of_mem (mem_image_of_mem _ he))
        ((val_mem _).mpr h1) ((val_mem _).mpr h2))

private noncomputable def marked (s r : ℕ) := (univ.filter fun x :
    Finset (Fin s × Fin s) × Finset (Fin s) × (Fin s × Fin s) =>
    IsInnerPolygonDissection s r x.1 x.2.1 ∧ x.2.2 ∈ inscribedPolygonEdges x.2.1).card

private def largeFaces (n r : ℕ) (D : Finset Chord) :=
  ((closure n D).filter fun p => dissectionFaceSize D p = r).card

private lemma marked_sum {n q r : ℕ} (eqn : q + r = n + 3) (hr : 3 ≤ r) :
    marked (n + 2) r = r * ∑ D ∈ Family n q, largeFaces n r D := by
  classical
  let pack (D : Finset (Fin (n + 2) × Fin (n + 2))) := D.image rawPair
  let S := univ.filter (fun D => pack D ∈ Family n q)
  have inner (D R) : (∑ e : Fin (n + 2) × Fin (n + 2),
      if IsInnerPolygonDissection (n + 2) r D R ∧ e ∈ inscribedPolygonEdges R then 1 else 0) =
      if pack D ∈ Family n q ∧ R.card = r ∧ cell (closure n (pack D)) (verts R) then r else 0 := by
    by_cases h : IsInnerPolygonDissection (n + 2) r D R
    · have rc := h.2.1; have mem := (region_iff n r q eqn D R).mp h
      rw [ite_eq_left mem]; simp only [h, true_and, ← sum_filter, sum_const,
        smul_eq_mul, mul_one, filter_mem_eq_inter, univ_inter]
      exact (edge_count R (by omega)).trans rc
    · have no := (region_iff n r q eqn D R).not.mp h; rw [ite_eq_right no]; simp [h]
  have atD (D) : (∑ R : Finset (Fin (n + 2)), if pack D ∈ Family n q ∧ R.card = r ∧
        cell (closure n (pack D)) (verts R) then r else 0) =
      if pack D ∈ Family n q then r * largeFaces n r (pack D) else 0 := by
    by_cases hd : pack D ∈ Family n q
    · simp only [hd, true_and, ite_true, ← sum_filter, sum_const,
        smul_eq_mul, largeFaces, faces_count n q r hr hd, mul_comm]
    · simp [hd]
  have expand : marked (n + 2) r = ∑ D, ∑ R, ∑ e : Fin (n + 2) × Fin (n + 2),
      if IsInnerPolygonDissection (n + 2) r D R ∧ e ∈ inscribedPolygonEdges R then 1 else 0 := by
    rw [marked, card_eq_sum_ones, sum_filter, Fintype.sum_prod_type]; apply sum_congr rfl
    intro D _; rw [Fintype.sum_prod_type]
  rw [expand]
  simp_rw [inner, atD]; rw [← sum_filter, mul_sum]
  apply sum_bij (fun D _ => pack D)
  · intro D h; exact (mem_filter.mp h).2
  · intro D _ Q _ h; apply Finset.image_injective raw_inj h
  · intro P hP
    let Q := univ.filter (fun e : Fin (n + 2) × Fin (n + 2) => rawPair e ∈ P)
    have eq : pack Q = P := by
      ext e; constructor
      · intro he; obtain ⟨x, hx, rfl⟩ := mem_image.mp he; exact (mem_filter.mp hx).2
      · intro he; have ok := chord_ok.mp (mem_powerset.mp (mem_filter.mp hP).1 he)
        let x : Fin (n + 2) × Fin (n + 2) := (⟨e.1, by omega⟩, ⟨e.2, by omega⟩)
        exact mem_image.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, he⟩, rfl⟩
    exact ⟨Q, mem_filter.mpr ⟨mem_univ _, eq ▸ hP⟩, eq⟩
  · intros; rfl

-- A marked part of size b accounts for all the excess over a composition into ones.

private lemma length_le_sum {l : List ℕ} (pos : ∀ v ∈ l, 0 < v) : l.length ≤ l.sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := pos a (by simp); have h := ih (fun x hx => pos x (by simp [hx])); simp; omega

private lemma ones_of_sum {l : List ℕ} (pos : ∀ v ∈ l, 0 < v) (bound : l.sum ≤ l.length) :
    l = List.replicate l.length 1 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ht (x) (hx : x ∈ l) := pos x (List.mem_cons_of_mem a hx)
    have ha := pos a List.mem_cons_self; have lo := length_le_sum ht
    simp only [List.sum_cons, List.length_cons] at bound
    have eq : a = 1 := by omega
    rw [eq, List.length_cons, List.replicate_succ]; exact congrArg (1 :: ·) (ih ht (by omega))

private lemma mark_blocks {n q b} (h : n + 1 = q + b) (c : Composition n) (len : c.length = q)
    (mem : b ∈ c.blocks) :
    ∃ i < q, c.blocks = List.replicate i 1 ++ b :: List.replicate (q - 1 - i) 1 := by
  obtain ⟨l, t, e⟩ := List.append_of_mem mem
  have pos : ∀ x ∈ l ++ b :: t, 0 < x := fun x hx => c.blocks_pos (e ▸ hx)
  have pl (x) (hx : x ∈ l) := pos x (List.mem_append_left _ hx)
  have pt (x) (hx : x ∈ t) := pos x (List.mem_append_right _ (List.mem_cons_of_mem b hx))
  have size := c.blocks_sum; have length := c.blocks_length.trans len
  rw [e, List.sum_append, List.sum_cons] at size
  rw [e, List.length_append, List.length_cons] at length
  have ll := length_le_sum pl; have lt := length_le_sum pt
  have left := ones_of_sum pl (by omega); have right := ones_of_sum pt (by omega)
  exact ⟨l.length, by omega, e.trans (congrArg₂ (· ++ ·) left
      (congrArg (b :: ·) (right.trans (by congr 1; omega))))⟩

private lemma marked_compositions {n q b : ℕ} (eqn : n + 1 = q + b) (hb : 1 < b) :
    (∑ c : Composition n with c.length = q, c.blocks.count b) = q := by
  classical
  let L (i : ℕ) := List.replicate i 1 ++ b :: List.replicate (q - 1 - i) 1
  have nb : 1 ≠ b := by omega
  have ct (c : Composition n) (lc : c.length = q) :
      c.blocks.count b = if b ∈ c.blocks then 1 else 0 := by
    split_ifs with mem
    · obtain ⟨i, _, e⟩ := mark_blocks eqn c lc mem; simp [e, List.count_replicate, nb]
    · exact List.count_eq_zero.mpr mem
  rw [sum_congr rfl (fun c hc => ct c (mem_filter.mp hc).2), ← sum_filter]
  simp only [sum_const, nsmul_eq_mul, mul_one]
  symm; trans (range q).card
  · exact (card_range _).symm
  apply card_bij (fun i hi => (⟨L i, by
    intro x hx; simp only [L, List.mem_append, List.mem_cons, List.mem_replicate] at hx; omega, by
    have := mem_range.mp hi; simp [L]; omega⟩ : Composition n))
  · intro i hi; have bound := mem_range.mp hi; simp [L, Composition.length]; omega
  · intro i hi j hj eq
    have el := congrArg Composition.blocks eq
    have ii (z : ℕ) : (L z).idxOf b = z := by simp [L, List.idxOf_append, Ne.symm nb]
    exact (ii i).symm.trans ((congrArg (List.idxOf b) el).trans (ii j))
  · intro c hc; obtain ⟨len, mem⟩ := mem_filter.mp hc
    obtain ⟨i, hi, eq⟩ := mark_blocks eqn c (mem_filter.mp len).2 mem
    exact ⟨i, mem_range.mpr hi, Composition.ext eq.symm⟩

private lemma flag_prod (b t : ℕ) (l : List ℕ) :
    (l.map (fun j => if j = b then t else 1)).prod = t ^ (l.count b) := by
  induction l with
  | nil => simp
  | cons a l ih => by_cases h : a = b <;> simp [h, ih, pow_succ']

-- Differentiate the color - count identity formally at weight one. Its linear coefficient
-- counts choices of a single distinguished face (or a single distinguished part).

private lemma choose_marked {n q r : ℕ} (hq : 0 < q) (hqn : q ≤ n) (hr : 4 ≤ r)
    (eqn : q + r = n + 3) :
    (n + 1) * (∑ D ∈ Family n q, largeFaces n r D) = (n + q).choose q * q := by
  classical
  have b : 1 < r - 2 := by omega
  let C := (univ : Finset (Composition n)).filter fun c => c.length = q
  have values (t : ℕ) :
      (n + 1) * (∑ D ∈ Family n q, t ^ largeFaces n r D) =
        (n + q).choose q * ∑ c ∈ C, t ^ c.blocks.count (r - 2) := by
    let γ (j : ℕ) := if j = r - 2 then t else 1
    have cmp := succ_mul_coloredPolygonDissectionCount_eq γ hq hqn
    rw [coloredPolygonDissectionCount, ite_eq_right (by omega), coloredCompositionCount] at cmp
    convert cmp using 2
    · apply sum_congr rfl; intro D hd
      dsimp [γ]; rw [← prod_filter, prod_const]
      apply congrArg (t ^ ·); apply congrArg Finset.card
      ext e; simp only [mem_filter, closure]; apply and_congr_right; intro _; omega
    · apply sum_congr rfl; intro c _; exact (flag_prod _ _ _).symm
  let lhs : Polynomial ℤ := Polynomial.C ((n : ℤ) + 1) *
    ∑ D ∈ Family n q, ((Polynomial.X : Polynomial ℤ) + 1) ^ largeFaces n r D
  let rhs : Polynomial ℤ := Polynomial.C ((n + q).choose q : ℤ) *
    ∑ c ∈ C, ((Polynomial.X : Polynomial ℤ) + 1) ^ c.blocks.count (r - 2)
  have eq : lhs = rhs := by
    apply Polynomial.eq_of_infinite_eval_eq
    apply (Set.infinite_range_of_injective (Nat.cast_injective (R := ℤ))).mono
    rintro _ ⟨t, rfl⟩; change lhs.eval (t:ℤ) = rhs.eval (t:ℤ)
    simp only [lhs, rhs, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
      Polynomial.eval_pow, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
    exact_mod_cast values (t + 1)
  have one := congrArg (fun p : Polynomial ℤ => p.coeff 1) eq
  simp only [lhs, rhs, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff,
    Polynomial.coeff_X_add_one_pow, Nat.choose_one_right] at one
  have count : (∑ c ∈ C, c.blocks.count (r - 2)) = q := marked_compositions (by omega) b
  have nat_eq : (n + 1) * (∑ D ∈ Family n q, largeFaces n r D) =
      (n + q).choose q * ∑ c ∈ C, c.blocks.count (r - 2) := by exact_mod_cast one
  rwa [count] at nat_eq

private lemma polygon_number (m r : ℕ) (hr : 4 ≤ r) :
    marked (m + r) r = r * (2 * m + r - 1).choose m := by
  let n := m + r - 2
  have eqn : m + 1 + r = n + 3 := by dsimp [n]; omega
  have h := choose_marked (n := n) (q := m + 1) (by omega) (by dsimp [n]; omega) hr eqn
  have top : n + (m + 1) = 2 * m + r - 1 := by omega
  have step := Nat.choose_succ_right_eq (2 * m + r - 1) m
  rw [top, step, show 2 * m + r - 1 - m = n + 1 by omega, mul_comm _ (n + 1)] at h
  have cancel := Nat.eq_of_mul_eq_mul_left (Nat.succ_pos n) h
  rw [show m + r = n + 2 by omega, marked_sum eqn (by omega), cancel]

private lemma no_polygon {s r : ℕ} (h : s < r) : marked s r = 0 := by
  classical
  apply card_eq_zero.mpr; apply eq_empty_iff_forall_notMem.mpr
  intro x hx; have sz := (mem_filter.mp hx).2.1.2.1; have bound := card_le_univ x.2.1
  rw [Fintype.card_fin] at bound; omega

end MarkedPolygon

private lemma spine_le {α : Type*} : ∀ t : BinaryTree α, leftSpineLength t ≤ t.numNodes
  | .nil => by simp [leftSpineLength]
  | .node _ l _ => by
    simp only [leftSpineLength, BinaryTree.numNodes]; have := spine_le l; omega

open Classical in
/-- **Descending strictly $k$-Naples parking functions and polygon dissections.** Let $n$ and
$k \ge 1$ be natural numbers and let $s = n + k + 1$. Then $s$ times the number of weakly
decreasing preferences of length $n$ that are $k$-Naples but not $(k - 1)$-Naples parking
functions equals the number of triples $(D, R, e)$ such that the set of diagonals $D$ and the
vertex set $R$ form a $(2k + 2)$-in-$s$ dissection of the convex $s$-gon with vertices
$0, \dots, s - 1$, and $e$ is an edge of the inscribed polygon with vertex set $R$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Theorem 6.3 (published as Proposition 6). -/
public theorem mul_descendingStrictNaplesCount_eq_card_dissection {n k : ℕ}
    (hk : 1 ≤ k) :
    (n + k + 1) * descendingStrictNaplesCount n k =
      (Finset.univ.filter fun x : Finset (Fin (n + k + 1) × Fin (n + k + 1)) ×
          Finset (Fin (n + k + 1)) × (Fin (n + k + 1) × Fin (n + k + 1)) =>
        IsInnerPolygonDissection (n + k + 1) (2 * k + 2) x.1 x.2.1 ∧
          x.2.2 ∈ inscribedPolygonEdges x.2.1).card := by
  change _ = MarkedPolygon.marked (n + k + 1) (2 * k + 2)
  by_cases small : n ≤ k
  · rw [MarkedPolygon.no_polygon (by omega)]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [descendingStrictNaplesCount_eq_card_binaryTree hk]
      simp only [Nat.mul_eq_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      right; intro t ht ⟨hl, hr⟩
      have h1 := spine_le t
      have h2 := spine_le t.right
      have hnodes : t.numNodes = k := by simpa using (BinaryTree.mem_treesOfNumNodesEq.mp ht)
      cases t with
      | nil => simp [leftSpineLength] at hl; omega
      | node a l r =>
        simp only [BinaryTree.numNodes, BinaryTree.right] at hnodes h2 hr
        simp only [leftSpineLength] at hl
        have h3 := spine_le l
        omega
    · have h := (descendingNaplesCount_eq_choose hn hk).2
      rw [Nat.choose_eq_zero_of_lt (by omega)] at h
      have h0 : descendingStrictNaplesCount n k = 0 := by exact_mod_cast (by simpa using h)
      rw [h0, Nat.mul_zero]
  have hn : 1 ≤ n := by omega
  have h := (descendingNaplesCount_eq_choose hn hk).2
  obtain ⟨m, hm⟩ : ∃ m, n = m + k + 1 := ⟨n - k - 1, by omega⟩
  have hs : n + k + 1 = m + (2 * k + 2) := by omega
  rw [hs, MarkedPolygon.polygon_number m (2 * k + 2) (by omega),
    show 2 * m + (2 * k + 2) - 1 = 2 * n - 1 by omega, ← hs]
  have bin := Nat.choose_mul_succ_eq (2 * n - 1) m
  rw [show 2 * n - 1 + 1 = 2 * n by omega, show 2 * n - m = n + k + 1 by omega] at bin
  have sym : (2 * n).choose (n + k + 1) = (2 * n).choose m := by
    rw [show 2 * n = (n + k + 1) + m by omega]; exact Nat.choose_symm_add
  apply Nat.cast_injective (R := ℚ)
  push_cast
  rw [h, sym]
  have bq : ((2 * n - 1).choose m : ℚ) * (2 * (n : ℚ)) =
      ((2 * n).choose m : ℚ) * ((n : ℚ) + k + 1) := by exact_mod_cast bin
  have hnQ : (n : ℚ) ≠ 0 := by positivity
  field_simp
  linear_combination (-1 : ℚ) * bq

end MetaMathlibExt

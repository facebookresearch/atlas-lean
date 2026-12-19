/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Data.Rat.Floor
public import Mathlib.Data.Finset.Image
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic

/-!
# The upper boundary of a finite set of symmetric Newton polygons
-/
namespace LowCodimensionNewtonPolygons
open Finset
private abbrev Seg :=
  ℕ × ℕ

private def slope (s : Seg) : ℚ :=
  (s.1 : ℚ) / s.2

private def primitive (s : Seg) : Prop :=
  0 < s.1 ∧ 2 * s.1 < s.2 ∧ s.1.Coprime s.2

private instance instPrim (s : Seg) : Decidable (primitive s) := by
  unfold primitive
  infer_instance

private def width (l : List Seg) : ℕ :=
  (l.map Prod.snd).sum

private def legal (g : ℕ) (l : List Seg) : Prop :=
  (∀ s ∈ l, primitive s) ∧ (l.map slope).Pairwise (· ≤ ·) ∧ width l ≤ g

private instance instLegal (g : ℕ) (l : List Seg) : Decidable (legal g l) := by
  unfold legal; infer_instance

private def slopes (g : ℕ) (l : List Seg) : List ℚ :=
  (l.flatMap fun s => List.replicate s.2 (slope s)) ++
    List.replicate (g - width l) (1 / 2)

private def cost (g : ℕ) (l : List ℚ) : ℤ :=
  ∑ j ∈ range g, ⌈(l.take (j + 1)).sum⌉

private def under (g : ℕ) (l r : List ℚ) : Prop :=
  ∀ j ∈ range (g + 1), (l.take j).sum ≤ (r.take j).sum

private instance instUnder (g : ℕ) (l r : List ℚ) : Decidable (under g l r) := by
  unfold under; infer_instance

private def blocks : Finset Seg :=
  ((range 11) ×ˢ (range 11)).filter primitive

private def choiceBlocks : List Seg :=
  [(1, 3), (1, 4), (1, 5), (2, 5), (1, 6), (1, 7), (2, 7), (3, 7), (1, 8), (3, 8), (1, 9),
    (2, 9), (4, 9), (1, 10), (3, 10)]

private lemma eqBlocks : choiceBlocks.toFinset = blocks := by decide +kernel

private def words (cap : ℕ) : ℕ → List (List Seg)
  | 0 => [[]]
  | n + 1 =>
    [] ::
      (choiceBlocks.flatMap fun s =>
        if s.2 ≤ cap then (words (cap - s.2) n).map (s :: ·) else [])

private lemma word (l : List Seg) (n cap : ℕ) (h : l.length ≤ n) (hc : width l ≤ cap)
    (hs : ∀ s ∈ l, s ∈ blocks) : l ∈ words cap n := by
  induction n generalizing l cap with
  | zero =>
    have e : l = [] := List.length_eq_zero_iff.mp (by omega); subst l
    simp [words]
  | succ n ih =>
    cases l with
    | nil => simp [words]
    | cons a t =>
      have ha := hs a List.mem_cons_self
      have hw : a.2 + width t ≤ cap := hc
      have ht : t ∈ words (cap - a.2) n :=
        ih _ _ (by simpa using h) (by omega)
          (fun v hv => hs v (List.mem_cons_of_mem _ hv))
      apply List.mem_cons_of_mem; apply List.mem_flatMap.mpr; refine ⟨a, ?_, ?_⟩
      · exact List.mem_toFinset.mp (eqBlocks.symm ▸ ha)
      · rw [ite_eq_left (by omega : a.2 ≤ cap)]; exact List.mem_map.mpr ⟨t, ht, rfl⟩

private lemma bound (l : List Seg) (h : ∀ s ∈ l, primitive s) : 3 * l.length ≤ width l := by
  induction l with
  | nil => simp [width]
  | cons s t ih =>
    have a := h s List.mem_cons_self; obtain ⟨x, y, _⟩ := a
    have z := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [width, List.map_cons, List.sum_cons, List.length_cons] at *; omega

private lemma validWords (g : ℕ) (hg : g ≤ 10) (l : List Seg) (h : legal g l) :
    l ∈ words g 3 := by
  obtain ⟨p, _, hw⟩ := h
  apply word _ _ _ (by have z := bound l p; omega) hw; intro s hs
  obtain ⟨a, b, c⟩ := p s hs
  have hh : s.2 ≤ width l :=
    List.single_le_sum (fun z _ => Nat.zero_le z) _ (List.mem_map_of_mem hs)
  apply mem_filter.mpr
  refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩, a, b, c⟩

private def allPolys (g : ℕ) : Finset (List ℚ) :=
  (((words g 3).filter (fun l => decide (legal g l))).toFinset).image (slopes g)

private lemma covers (g : ℕ) (hg : g ≤ 10) (r : List ℚ) :
    r ∈ allPolys g ↔ ∃ l : List Seg, legal g l ∧ slopes g l = r := by
  constructor
  · intro h; obtain ⟨l, h, e⟩ := mem_image.mp h
    exact ⟨l, (of_decide_eq_true (List.mem_filter.mp (List.mem_toFinset.mp h)).2), e⟩
  · rintro ⟨l, h, rfl⟩
    exact
      mem_image.mpr
        ⟨l,
          List.mem_toFinset.mpr
            (List.mem_filter.mpr ⟨validWords g hg l h, decide_eq_true h⟩),
          rfl⟩

private def topSeg : Fin 6 → List (List Seg) :=
  ![[[(2, 5)]], [[(1, 3)]], [[(1, 3), (1, 3)]], [[(1, 4)], [(2, 7)]], [[(1, 4), (1, 3)]],
    [[(1, 5), (2, 5)], [(1, 4), (1, 4)]]]

private def tops (j : Fin 6) : Finset (List ℚ) :=
  (topSeg j).toFinset.image (slopes (j.val + 5))

private def small (j : Fin 6) : Finset (List ℚ) :=
  (allPolys (j.val + 5)).filter fun p =>
    cost (j.val + 5) p ≤ 2 * ((j.val + 5 : ℕ) : ℤ) - 2

private def checks (j : Fin 6) : Prop :=
  let g := j.val + 5
  (small j).card = (![4, 5, 7, 9, 11, 14] : Fin 6 → ℕ) j ∧
    (∀ r ∈ allPolys g, r ∈ small j ↔ ∃ p ∈ tops j, under g r p) ∧
      (∀ p ∈ tops j, p ∈ small j ∧ ∀ r ∈ small j, under g p r → r = p)

private instance instChecks (j : Fin 6) : Decidable (checks j) := by
  unfold checks
  infer_instance

set_option maxHeartbeats 3000000 in
-- The kernel compares every admissible polygon with the extremal polygons in six dimensions.
set_option maxRecDepth 30000 in
private lemma checked (j : Fin 6) : checks j := by fin_cases j <;> decide +kernel

/--
**Maximal Newton polygons at the low-codimension cutoff.** For $5\le g\le10$, consider the
convex polygons $N$ from $(0,0)$ to $(2g,g)$ with integral breakpoints and nondecreasing
slopes strictly between zero and one. Require the multiplicity of each slope to equal its
horizontal length and to equal the multiplicity of its complement to one. Put
$c(N)=\sum_{j=1}^{g}\lceil N(j)\rceil$. Order the polygons by pointwise height.

A polygon satisfies $c(N)\le2g-2$ precisely when it is pointwise at most one of the maximal
polygons specified by these first-half slopes. Write $r^{[m]}$ for slope $r$ over horizontal
length $m$; symmetry supplies the second half. For $g=5$ the maximum is $(2/5)^{[5]}$. For
$g=6$ it is $(1/3)^{[3]},(1/2)^{[3]}$, and for $g=7$ it is $(1/3)^{[6]},(1/2)^{[1]}$. For
$g=8$ the two maxima are $(1/4)^{[4]},(1/2)^{[4]}$ and $(2/7)^{[7]},(1/2)^{[1]}$. For $g=9$
the maximum is $(1/4)^{[4]},(1/3)^{[3]},(1/2)^{[2]}$. For $g=10$ the two maxima are
$(1/5)^{[5]},(2/5)^{[5]}$ and $(1/4)^{[8]},(1/2)^{[2]}$. The numbers satisfying the cutoff,
in increasing genus, are $4,5,7,9,11,14$. This classifies polygons, not their occurrence on
a Jacobian.

Source: Valentijn Karemaker, [Geometry and arithmetic of moduli spaces of abelian varieties in positive characteristic](https://swc-math.github.io/aws/2024/2024KaremakerNotes.pdf#page=14), §2.3, Definitions 2.23 and 2.30, pp. 13–14, and Theorem 2.34(3), p. 15. The finite maximal polygons and counts are derived here for the cutoff in Rachel Pries, [The Torelli locus and Newton polygons](https://swc-math.github.io/aws/2024/2024PriesNotes.pdf#page=74), §9.6, Question 9.6.1, p. 74.
-/
public theorem maximal_low_codimension_newton_polygons_without_zero_slopes (j : Fin 6) :
    let g := j.val + 5
    let slope (s : ℕ × ℕ) : ℚ := (s.1 : ℚ) / s.2
    let blocks (l : List (ℕ × ℕ)) : Prop :=
      (∀ s ∈ l, 0 < s.1 ∧ 2 * s.1 < s.2 ∧ s.1.Coprime s.2) ∧
        (l.map slope).Pairwise (· ≤ ·) ∧ (l.map Prod.snd).sum ≤ g
    let slopes (l : List (ℕ × ℕ)) : List ℚ :=
      (l.flatMap fun s => List.replicate s.2 (slope s)) ++
        List.replicate (g - (l.map Prod.snd).sum) (1 / 2)
    let belowN (l r : List ℚ) : Prop :=
      ∀ i ∈ range (g + 1), (l.take i).sum ≤ (r.take i).sum
    let c (l : List ℚ) : ℤ := ∑ i ∈ range g, ⌈(l.take (i + 1)).sum⌉
    let maxima : Fin 6 → List (List (ℕ × ℕ)) :=
      ![[[(2, 5)]], [[(1, 3)]], [[(1, 3), (1, 3)]], [[(1, 4)], [(2, 7)]],
        [[(1, 4), (1, 3)]], [[(1, 5), (2, 5)], [(1, 4), (1, 4)]]]
    let T := ((maxima j).toFinset.image slopes)
    ∃ P : Finset (List ℚ),
      (∀ r, r ∈ P ↔ ∃ l, blocks l ∧ slopes l = r ∧ c r ≤ 2 * (g : ℤ) - 2) ∧
        P.card = (![4, 5, 7, 9, 11, 14] : Fin 6 → ℕ) j ∧
          (∀ l, blocks l → (slopes l ∈ P ↔ ∃ t ∈ T, belowN (slopes l) t)) ∧
            ∀ t ∈ T, t ∈ P ∧ ∀ r ∈ P, belowN t r → r = t := by
  intro g s b sl h c m t; have hg : g ≤ 10 := by dsimp [g]; omega
  obtain ⟨num, dom, maximal⟩ := checked j; refine ⟨small j, ?_, num, ?_, maximal⟩
  · intro r; change r ∈ (allPolys g).filter _ ↔ _; rw [mem_filter, covers g hg]
    constructor
    · rintro ⟨⟨l, hl, e⟩, hc⟩; exact ⟨l, hl, e, hc⟩
    · rintro ⟨l, hl, e, hc⟩; exact ⟨⟨l, hl, e⟩, hc⟩
  · intro l hl; exact dom _ ((covers g hg _).mpr ⟨l, hl, rfl⟩)


end LowCodimensionNewtonPolygons

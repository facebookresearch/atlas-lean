/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Corner certificates for rectangular map labels

This module proves a finite certificate characterization for placing axis-parallel
rectangular labels with a corner at each anchor; it proves no complexity result.

Relation to the encoded model `MapLabelingFourPositionFeasible` in
`CSLibExt.Complexity.NPComplete.MapLabelingFourPositionDefs` (not proved here): that model
uses integer points, square labels of side $p/q$ for all points, and corner bits in `Fin 2`.
Specializing this module to those inputs, the lower corner of label $j$ on an axis is the
coordinate minus $(p/q)$ times its bit, and the pair test on that axis says the difference of
two such corners has absolute value at least $p/q$; multiplied by $q$, this is the encoded
model's inequality.
-/

@[expose] public section

namespace CornerLabels

private abbrev Point := ℚ × ℚ
private abbrev Choice := Bool × Bool
private def low (a w : ℚ) (right : Bool) := if right then a-w else a

/-- **Recover the lower corner from two orientation bits.**
An anchor has two rational coordinates. In each dimension the corresponding bit says
whether the anchor is the high endpoint of that interval. Subtract that side length on
exactly the selected axes to obtain the lower corner.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Map labeling, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The orientation
encoding implements the source's corner requirement. -/
@[no_expose] def locate (a size : ℚ × ℚ) (c : Bool × Bool) : ℚ × ℚ :=
  (low a.1 size.1 c.1,low a.2 size.2 c.2)

/-- **Which lower corners place an anchor at a rectangle corner.**
In each dimension the anchor must equal the low endpoint or the low endpoint plus the
specified length. This requirement does not prescribe which corner is chosen.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Map labeling, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. This spells out the
anchoring relation for axis-aligned labels. -/
def Anchored (a size p : ℚ × ℚ) : Prop :=
  (a.1 = p.1 ∨ a.1 = p.1 + size.1) ∧ (a.2 = p.2 ∨ a.2 = p.2 + size.2)

private theorem axis (a w p : ℚ) : (a = p ∨ a = p+w) ↔ ∃ c, low a w c = p := by
  constructor
  · rintro (h|h)
    · exact ⟨false,h⟩
    · exact ⟨true,by dsimp [low]; linarith⟩
  · rintro ⟨c,rfl⟩; cases c <;> simp [low]

private theorem corners (a w p : Point) : Anchored a w p ↔ ∃ c, locate a w c = p := by
  obtain ⟨x,y⟩ := a; obtain ⟨b,d⟩ := w; obtain ⟨u,v⟩ := p
  simp only [Anchored,axis,Prod.exists,locate,Prod.mk.injEq]
  aesop

/-- **Contact-permitting separation test.**
Two rectangles with given lower corners and dimensions pass if one ends before or exactly
where the other begins on at least one axis. Boundary contact is allowed.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Map labeling, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source does not
specify whether boundary contact is allowed; allowing edge and corner contact is a convention
here. -/
def separated (p w q d : ℚ × ℚ) : Bool := decide
  (p.1+w.1 ≤ q.1 ∨ q.1+d.1 ≤ p.1 ∨ p.2+w.2 ≤ q.2 ∨ q.2+d.2 ≤ p.2)

private def inside (p w z : Point) : Prop :=
  p.1 < z.1 ∧ z.1 < p.1+w.1 ∧ p.2 < z.2 ∧ z.2 < p.2+w.2

private theorem overlap1 (a b c d : ℚ) (hb : 0 < b) (hd : 0 < d) :
    (∃ z, a < z ∧ z < a+b ∧ c < z ∧ z < c+d) ↔ a < c+d ∧ c < a+b := by
  constructor
  · rintro ⟨z,_,_,_,_⟩; constructor <;> linarith
  · rintro ⟨x,y⟩
    have h : max a c < min (a+b) (c+d) := by simp [max_lt_iff,lt_min_iff,hb,hd,x,y]
    refine ⟨(max a c + min (a+b) (c+d))/2,?_,?_,?_,?_⟩ <;>
      linarith [le_max_left a c,le_max_right a c,min_le_left (a+b) (c+d),min_le_right (a+b) (c+d)]

private theorem separated_iff (p w q d : Point) (hw : 0 < w.1 ∧ 0 < w.2)
    (hd : 0 < d.1 ∧ 0 < d.2) : separated p w q d = true ↔ ¬ ∃ z, inside p w z ∧ inside q d z := by
  have ex : (∃ z, inside p w z ∧ inside q d z) ↔
      (p.1 < q.1+d.1 ∧ q.1 < p.1+w.1) ∧ (p.2 < q.2+d.2 ∧ q.2 < p.2+w.2) := by
    rw [←overlap1 _ _ _ _ hw.1 hd.1,←overlap1 _ _ _ _ hw.2 hd.2]
    simp only [Prod.exists,inside]; aesop
  rw [ex]; simp only [separated,decide_eq_true_eq]; grind

/-- **A two-bit certificate per label is sound and complete.**
Take $n$ anchors with rational coordinates and, for each, a rectangle width and height, all
positive. There are exactly $4^n$ orientation vectors (two bits per anchor). Some orientation
vector passes the separation test for every pair of distinct labels, with lower corners
recovered from the bits, if and only if some choice of lower corners anchored at the given
points makes the open rectangles of every two distinct labels disjoint.

Source: A. Maheshwari and M. Smid, Introduction to Theory of Computation, 29 August 2024,
§6.5.4, Map labeling, p. 235,
<https://cglab.ca/~michiel/TheoryOfComputation/TheoryOfComputation.pdf>. The source specifies
the placement problem. Positive widths and heights, fixed axes, rational coordinates and
allowing edge or corner contact are conventions here; the source does not specify the contact
convention. The certificate characterization and the count are derived here. -/
theorem certificates (n : Nat) (a w : Fin n → ℚ × ℚ) (hw : ∀ i, 0 < (w i).1 ∧ 0 < (w i).2) :
    (Fintype.card (Fin n → Bool × Bool) = 4^n) ∧
    ((∃ c : Fin n → Bool × Bool, ∀ i j, i ≠ j →
      separated (locate (a i) (w i) (c i)) (w i) (locate (a j) (w j) (c j)) (w j) = true) ↔
    ∃ p : Fin n → ℚ × ℚ, (∀ i, Anchored (a i) (w i) (p i)) ∧ ∀ i j, i ≠ j →
      ¬ ∃ z : ℚ × ℚ, ( (p i).1 < z.1 ∧ z.1 < (p i).1+(w i).1 ∧
        (p i).2 < z.2 ∧ z.2 < (p i).2+(w i).2 ) ∧
        ((p j).1 < z.1 ∧ z.1 < (p j).1+(w j).1 ∧ (p j).2 < z.2 ∧ z.2 < (p j).2+(w j).2)) := by
  refine ⟨by simp,?_⟩
  constructor
  · rintro ⟨c,hc⟩
    exact ⟨fun i => locate (a i) (w i) (c i),fun i => (corners _ _ _).2 ⟨_,rfl⟩,
      fun i j hij => (separated_iff _ _ _ _ (hw i) (hw j)).1 (hc i j hij)⟩
  · rintro ⟨p,ha,hd⟩; choose c hc using fun i => (corners _ _ _).1 (ha i)
    refine ⟨c,fun i j hij => ?_⟩
    rw [hc,hc]; exact (separated_iff _ _ _ _ (hw i) (hw j)).2 (hd i j hij)

end CornerLabels

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.CommunicationComplexity.RectangleDAG

@[expose] public section

namespace MathlibExt.Computability.CommunicationComplexity

open scoped Classical in
/-- **A zero rectangle gives a halving choice.** Suppose $R$ is a zero-monochromatic rectangle
containing the current input $(x,y)$, and $\mathcal B$ is a finite indexed family of
one-monochromatic rectangles for the same Boolean function. Either the row side of $R$ contains
$x$ and meets the row sides of at most half the family, or its column side contains $y$ and
meets the column sides of at most half the family. Intersections are counted by index, so the
rectangles within $\mathcal B$ need not be distinct or disjoint.

Source: A. Rao and A. Yehudayoff, *Communication Complexity*, author draft of 2016-02-22,
<https://yehudayoff.net.technion.ac.il/files/2016/03/book.pdf>, Chapter 1, Definition 1.10 and
Claim 1.11, pp. 20–21, for a rectangle of a 0-cover and the rectangles of a 1-cover; the version
for an arbitrary indexed family counted with multiplicity is proved here. -/
theorem rectangle_halving_choice {X Y ι : Type*} [Fintype ι] (f : X → Y → Bool)
    (R : Rectangle X Y) (B : ι → Rectangle X Y) {x : X} {y : Y} (hxy : (x, y) ∈ R.points)
    (h₀ : ∀ p ∈ R.points, f p.1 p.2 = false)
    (h₁ : ∀ i, ∀ p ∈ (B i).points, f p.1 p.2 = true) :
    (x ∈ R.1 ∧
      2 * (Finset.univ.filter fun i => (R.1 ∩ (B i).1).Nonempty).card ≤ Fintype.card ι) ∨
    (y ∈ R.2 ∧
      2 * (Finset.univ.filter fun i => (R.2 ∩ (B i).2).Nonempty).card ≤ Fintype.card ι) := by
  classical
  let H := Finset.univ.filter fun i => (R.1 ∩ (B i).1).Nonempty
  let V := Finset.univ.filter fun i => (R.2 ∩ (B i).2).Nonempty
  have dis : Disjoint H V := by
    apply Finset.disjoint_left.mpr
    intro i hi vi
    obtain ⟨u, hu, hu'⟩ := (Finset.mem_filter.mp hi).2
    obtain ⟨v, hv, hv'⟩ := (Finset.mem_filter.mp vi).2
    exact Bool.false_ne_true ((h₀ (u, v) ⟨hu, hv⟩).symm.trans (h₁ i (u, v) ⟨hu', hv'⟩))
  have bound := Finset.card_le_univ (H ∪ V)
  rw [Finset.card_union_of_disjoint dis] at bound
  by_cases h : 2 * H.card ≤ Fintype.card ι
  · exact Or.inl ⟨hxy.1, h⟩
  · exact Or.inr ⟨hxy.2, show 2 * V.card ≤ Fintype.card ι by omega⟩

end MathlibExt.Computability.CommunicationComplexity

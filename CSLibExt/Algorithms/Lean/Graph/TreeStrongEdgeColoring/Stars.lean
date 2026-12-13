/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.Graph.TreeStrongEdgeColoring.Palette
import Mathlib.Data.Finset.Sort

/-!
# Extending colors across a pair of adjacent stars

Color the shared edge as it is already colored at the parent. Assign the other child
edges distinct colors not used anywhere on the parent's star. This works with one global
palette: the number of colors required for this pair is the degree sum minus one.
-/

public section

namespace Cslib.Algorithms.Lean.TreeStrongEdgeColoring

open Finset SimpleGraph

variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

-- Pair the sorted elements of the smaller set with the first elements of the larger set.
private def assign (A : Finset (Fin n)) (B : Finset ℕ) (x : Fin n) : ℕ :=
  if h : x ∈ A ∧ A.card ≤ B.card then
    let i := (A.orderIsoOfFin rfl).symm ⟨x,h.1⟩
    B.orderEmbOfFin rfl (i.castLE h.2)
  else 0

private lemma assign_spec {A : Finset (Fin n)} {B : Finset ℕ} (room : A.card ≤ B.card) :
    (∀ x ∈ A, assign A B x ∈ B) ∧ Set.InjOn (assign A B) (A : Set (Fin n)) := by
  constructor
  · intro x m; simp only [assign,dite_eq_left (And.intro m room)]; exact orderEmbOfFin_mem ..
  · intro x hx y hy eq
    change x ∈ A at hx; change y ∈ A at hy
    simp only [assign,dite_eq_left (And.intro hx room),dite_eq_left (And.intro hy room)] at eq
    have hh := (B.orderEmbOfFin rfl).injective eq
    have ix := congrArg Fin.val hh
    exact congrArg Subtype.val ((A.orderIsoOfFin rfl).symm.injective (Fin.ext ix))

/-- **Valid colors on one star.** All incident edges have different colors in the
global two-star palette. The labels are indexed by the neighboring vertices.

Source: the palette bound of Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5).
The local star labeling is used in the construction here. -/
@[expose] def RowOK (u : Fin n) (l : Fin n → ℕ) :=
  (∀ x, G.Adj u x → l x < starBound G) ∧ Set.InjOn l (G.neighborFinset u : Set (Fin n))

/-- **Compatibility of a pair of star labelings.** Both endpoints give the common
edge the same color, and no other edge in either star repeats a color in the other star.

Source: Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5), use the clique
on the two stars. The compatibility condition is expressed here. -/
@[expose] def Compatible (u v : Fin n) (l r : Fin n → ℕ) :=
  l v = r u ∧ ∀ x y, G.Adj u x → G.Adj v y → l x = r y → x = v ∧ y = u

/-- **Starting a star from an empty palette assignment.** Give the root's neighbors
distinct colors in increasing order, using only the global two-star palette.

Source: constructed here for Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
def rootRow (u : Fin n) := assign (G.neighborFinset u) (range (starBound G))

/-- **The initial star fits.** Root-star colors are distinct and bounded even when
the root is isolated.

Source: proved here from Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
theorem rootRow_ok (u : Fin n) : RowOK G u (rootRow G u) := by
  have ok := assign_spec (A := G.neighborFinset u) (B := range (starBound G))
    (by simpa using degree_le G u)
  exact ⟨fun x m => mem_range.mp (ok.1 x ((G.mem_neighborFinset _ _).mpr m)),ok.2⟩

/-- **Coloring a child’s star.** Across an original edge $uv$, start with a valid parent
row: its incident edges have distinct colors below the two-star bound. Copy the shared edge
color and assign the other neighbors of $v$ distinct colors unused at $u$. The function
does not reject an invalid parent row or check that $u$ and $v$ are adjacent.

Source: direct reconstruction here for the index in Kloks et al.,
[§2, Theorem 4, (1)](https://arxiv.org/pdf/1110.3583v2#page=5). -/
def childRow (u v : Fin n) (l : Fin n → ℕ) (y : Fin n) : ℕ :=
  if y = u then l v else assign ((G.neighborFinset v).erase u)
    (range (starBound G) \ (G.neighborFinset u).image l) y

/-- **Extension across an original edge.** Any valid row at its parent extends to a
valid, compatible row at its child. The other child edges use at most $d(v)-1$ unused
colors. No ordering assumption is imposed on the parent's colors.

Source: the bound is Kloks et al., [§2, (1)](https://arxiv.org/pdf/1110.3583v2#page=5);
the compatible extension is proved here. -/
theorem childRow_ok {u v : Fin n} (uv : G.Adj u v) {l} (ok : RowOK G u l) :
    RowOK G v (childRow G u v l) ∧ Compatible G u v l (childRow G u v l) := by
  let A := (G.neighborFinset v).erase u; let taken := (G.neighborFinset u).image l
  let B := range (starBound G) \ taken
  have sub : taken ⊆ range (starBound G) := by
    intro z m; obtain ⟨x,hx,rfl⟩ := mem_image.mp m
    exact mem_range.mpr (ok.1 _ ((G.mem_neighborFinset _ _).mp hx))
  have room : A.card ≤ B.card := by
    have b := pair_le G uv
    dsimp only [A,B,taken]; rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr uv.symm),
      card_sdiff_of_subset sub,card_image_of_injOn ok.2,card_range,G.card_neighborFinset_eq_degree,
      G.card_neighborFinset_eq_degree]; omega
  obtain ⟨values,inj⟩ := assign_spec room
  have fresh {y} (m : G.Adj v y) (ne : y ≠ u) :
      childRow G u v l y ∈ B := by
    rw [childRow,ite_eq_right ne]
    exact values _ (mem_erase.mpr ⟨ne,(G.mem_neighborFinset _ _).mpr m⟩)
  have shared : childRow G u v l u = l v := by simp [childRow]
  have used (x) (m : G.Adj u x) : l x ∈ taken :=
    mem_image_of_mem _ ((G.mem_neighborFinset _ _).mpr m)
  have apart {x y} (m : G.Adj u x) (hy : G.Adj v y) (ne : y ≠ u) : l x ≠ childRow G u v l y :=
    fun eq => (mem_sdiff.mp (fresh hy ne)).2 (eq ▸ used x m)
  refine ⟨⟨?_,?_⟩,⟨shared.symm,?_⟩⟩
  · intro y m; by_cases e : y = u
    · subst y; exact shared ▸ ok.1 v uv
    · exact mem_range.mp (mem_sdiff.mp (fresh m e)).1
  · intro a ha b hb eq; by_cases a0 : a = u
    · subst a; by_contra b0
      exact apart uv ((G.mem_neighborFinset _ _).mp hb) (Ne.symm b0) (shared ▸ eq)
    · by_cases b0 : b = u
      · subst b
        exact False.elim (apart uv ((G.mem_neighborFinset _ _).mp ha) a0 (shared ▸ eq.symm))
      · exact inj (mem_erase.mpr ⟨a0,ha⟩) (mem_erase.mpr ⟨b0,hb⟩)
          (by simpa [childRow,a0,b0] using eq)
  · intro x y hx hy eq; by_cases e : y = u
    · subst y; rw [shared] at eq
      exact ⟨ok.2 ((G.mem_neighborFinset _ _).mpr hx) ((G.mem_neighborFinset _ _).mpr uv) eq,rfl⟩
    · exact False.elim (apart hx hy e eq)

end Cslib.Algorithms.Lean.TreeStrongEdgeColoring

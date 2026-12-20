/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic

/-! # Edge-disjoint four-clique screens in a random graph -/

@[expose] public section
namespace CliqueScreen

/-- **Six edge positions among four labeled vertices.**
Use ordered pairs $i<j$ of part labels from zero through three. This chooses one orientation
per undirected edge and excludes loops. The first part, not a field element, orders endpoints.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 exercises, Exercise 1, p. 279, and chapter opening, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. These six tests implement the
four-clique obstruction in the exercise's hint. -/
abbrev Pair4 := {z : Fin 4 × Fin 4 // z.1 < z.2}

/-- **Edge of an affine four-vertex candidate.**
For slope $a$ and intercept $b$ take vertex $(i,ai+b)$ in part $i$. Select two distinct
parts by the indicated edge index. The construction is used over a prime field with at
least five elements, so all four part coordinates are distinct in the field.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 exercises, Exercise 1, p. 279, and chapter opening, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This arrangement of candidates is
constructed here for independent edge tests. -/
def edge {p : Nat} (line : ZMod p × ZMod p) (z : Pair4) :
    (Fin 4 × ZMod p) × (Fin 4 × ZMod p) :=
  ((z.val.1,line.1*(z.val.1.val : ZMod p)+line.2),(z.val.2,line.1*(z.val.2.val : ZMod p)+line.2))

/-- **No edge is shared by two distinct affine tests.**
For prime $p≥5$, the pair consisting of a line and a part pair is determined by its edge.
Consequently the $p^2$ candidates test disjoint groups of six undirected edge bits. The
part ordering recovers the canonical orientation without any symmetry assumption on storage.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 exercises, Exercise 1, p. 279, and chapter opening, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the independence-enabling
property of the affine construction supplied here. -/
theorem disjoint_edges {p : Nat} [Fact p.Prime] (hp : 5 ≤ p) :
    Function.Injective (fun z : (ZMod p × ZMod p) × Pair4 => edge z.1 z.2) := by
  rintro ⟨⟨a,b⟩,⟨⟨i,j⟩,ij⟩⟩ ⟨⟨c,d⟩,⟨⟨k,l⟩,kl⟩⟩ eq
  change ((i,a*(i.val : ZMod p)+b),(j,a*(j.val : ZMod p)+b)) =
    ((k,c*(k.val : ZMod p)+d),(l,c*(l.val : ZMod p)+d)) at eq
  change i.val < j.val at ij
  obtain ⟨ei,ej⟩ := Prod.mk.inj eq
  obtain ⟨rfl,s⟩ := Prod.mk.inj ei; obtain ⟨rfl,t⟩ := Prod.mk.inj ej
  have ne : (i.val : ZMod p) ≠ j.val := by
    intro h; have hv := congrArg ZMod.val h
    rw [ZMod.val_natCast_of_lt (by omega),ZMod.val_natCast_of_lt (by omega)] at hv; omega
  have cancel : (a-c)*((i.val : ZMod p)-j.val) = 0 := by linear_combination s - t
  have ac := (mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr ne)
  have e : a=c := sub_eq_zero.mp ac; subst c; have e : b=d := add_left_cancel s; subst d; rfl

/-- **Obstruction to three-coloring and exact number of failed test masks.**
For prime $p\ge5$, the $p^2$ affine candidates (one per line $(a,b)$ over $\mathbb Z/p$, with
vertex $(i,ai+b)$ in part $i$ for $i=0,1,2,3$) each test six edges, all distinct across the
entire family: the line and the part pair are determined by the edge. For every candidate and
every map from the vertices $\{0,1,2,3\}\times\mathbb Z/p$ to three colors, one of the
candidate's six edges has both endpoints of the same color. Assigning one of the $64$ true/false
masks on six edges to each candidate gives $64^{p^2}$ assignments, and exactly $63^{p^2}$ of them
use no all-true mask.

Source: S. Arora and B. Barak, Computational Complexity: A Modern Approach, 8 January 2007
draft, Chapter 15 exercises, Exercise 1, p. 279, and chapter opening, p. 269,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The book suggests four-cliques. The
packing and exact finite mask count below are additional, not a full expected-time algorithm
for three-colorability. -/
theorem screen {p : Nat} [Fact p.Prime] (hp : 5 ≤ p) :
    (∀ (line : ZMod p × ZMod p) (color : Fin 4 × ZMod p → Fin 3),
      ∃ z : Pair4, color (edge line z).1 = color (edge line z).2) ∧
    Function.Injective (fun z : (ZMod p × ZMod p) × Pair4 => edge z.1 z.2) ∧
    Fintype.card ((ZMod p × ZMod p) → Pair4 → Bool) = 64^(p^2) ∧
    Fintype.card ((ZMod p × ZMod p) → {f : Pair4 → Bool // f ≠ fun _ => true}) = 63^(p^2) := by
  classical
  have six : Fintype.card Pair4 = 6 := by decide
  have total : Fintype.card (Pair4 → Bool) = 64 := by simp [six]
  have fail : Fintype.card {f : Pair4 → Bool // f ≠ fun _ => true} = 63 := by
    rw [Fintype.card_subtype_compl]; simp [total]
  refine ⟨?_,disjoint_edges hp,by simp [total,pow_two],by simp [fail,pow_two]⟩
  intro line color
  let f := fun i : Fin 4 => color (i,line.1*(i.val : ZMod p)+line.2)
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by decide)
  rcases lt_or_gt_of_ne ne with h|h
  · exact ⟨⟨(i,j),h⟩,e⟩
  · exact ⟨⟨(j,i),h⟩,e.symm⟩

end CliqueScreen

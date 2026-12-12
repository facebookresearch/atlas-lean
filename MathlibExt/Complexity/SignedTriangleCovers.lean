/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.Data.Matrix.Block
import Mathlib.GroupTheory.Perm.Finite
public import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic

/-!
# Pairing cycle covers of a signed triangle

Index the three vertices in the order top, lower left, lower right. Every increasing arc has
weight one, every decreasing arc weight minus one, and there are no loops. Only the two directed
three-cycles survive. To count covers after adjoining the triangle to a graph of any size, we
first discard the permutations that cross between the two parts.

Source: S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, joint draft,
8 January 2007, Example 9.9 and Figure 9.2, printed pp. 175–176,
<https://theory.cs.princeton.edu/complexity/book.pdf>. This is the cancellation example, not the
four-vertex gadget or a reduction in the later proof.
-/

public section

namespace ComplexityTheory.SignedTriangle

open Equiv Finset

/-- **Signed directed triangle with two opposite cycle covers.**
On three ordered vertices there are no loops. The arc from $i$ to $j$ has weight $+1$ for
$i<j$ and $-1$ for $j<i$. The entries are integers and rows denote the source vertex.

Source: Arora and Barak, 8 January 2007 draft, Example 9.9 and Figure 9.2, pp. 175–176,
<https://theory.cs.princeton.edu/complexity/book.pdf>. Vertices are indexed top, left, right
as in the figure. -/
@[expose] def triangle : Matrix (Fin 3) (Fin 3) ℤ := fun i j ↦
  if i = j then 0 else if i < j then 1 else -1

private abbrev weight {V : Type*} [Fintype V] (A : Matrix V V ℤ) (e : Perm V) := ∏ i, A i (e i)

private def forward : Perm (Fin 3) := finRotate 3

private theorem triangle_weights (e : Perm (Fin 3)) : weight triangle e =
    if e = forward then -1 else if e = forward.symm then 1 else 0 := by
  revert e; decide

private theorem permanent_row {V : Type*} [Fintype V] [DecidableEq V] (A : Matrix V V ℤ) :
    A.permanent = ∑ e, weight A e := by rw [← Matrix.permanent_transpose]; rfl

variable {V : Type*} [Fintype V]

private def block (e : Perm V × Perm (Fin 3)) : Perm (V ⊕ Fin 3) := e.1.sumCongr e.2

private theorem split_weight (A : Matrix V V ℤ) (B : Matrix V (Fin 3) ℤ) (e : Perm V)
    (t : Perm (Fin 3)) : weight (Matrix.fromBlocks A B 0 triangle) (block (e, t)) =
    weight A e * weight triangle t := by
  unfold weight; rw [Fintype.prod_sum_type]; rfl

private theorem of_nonzero (A : Matrix V V ℤ) (B : Matrix V (Fin 3) ℤ) (s : Perm (V ⊕ Fin 3))
    (hw : weight (Matrix.fromBlocks A B 0 triangle) s ≠ 0) : ∃ e, block e = s := by
  apply Perm.mem_sumCongrHom_range_of_perm_mapsTo_inl
  apply (Perm.perm_mapsTo_inl_iff_mapsTo_inr s).mpr
  rintro _ ⟨j, rfl⟩
  cases h : s (.inr j) with
  | inr i => exact ⟨i, rfl⟩
  | inl i =>
    exfalso; apply hw
    apply Finset.prod_eq_zero (mem_univ (Sum.inr j)); rw [h]; rfl

/-- **Every nonzero cover extends an old cover in exactly two possible orientations.**
Put an arbitrary integer matrix $A$ beside the triangle, allow any weights from old vertices
into the triangle, but none back. A permutation has nonzero weight precisely if it restricts
to a nonzero old cover and takes the forward or reverse three-cycle. For an old cover of weight
$w$ these two distinct extensions have weights $-w$ and $w$, respectively.

Source: Arora and Barak, 8 January 2007 draft, Example 9.9 and Figure 9.2, pp. 175–176,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The source pairs covers of a disjoint
component; allowing one-way arcs does not introduce a mixed cycle cover. -/
theorem extensions (A : Matrix V V ℤ) (B : Matrix V (Fin 3) ℤ) (s : Perm (V ⊕ Fin 3)) :
    let M := Matrix.fromBlocks A B 0 triangle
    ((∏ i, M i (s i)) ≠ 0 ↔ ∃ e : Perm V, (∏ i, A i (e i)) ≠ 0 ∧
      (s = e.sumCongr (finRotate 3) ∨ s = e.sumCongr (finRotate 3).symm)) ∧
    ∀ e : Perm V, e.sumCongr (finRotate 3) ≠ e.sumCongr (finRotate 3).symm ∧
      (∏ i, M i ((e.sumCongr (finRotate 3)) i)) = -(∏ i, A i (e i)) ∧
      (∏ i, M i ((e.sumCongr (finRotate 3).symm) i)) = ∏ i, A i (e i) := by
  intro M
  have hf : forward ≠ forward.symm := by decide
  have neg (e : Perm V) : weight M (e.sumCongr forward) = -weight A e := by
    change weight (Matrix.fromBlocks A B 0 triangle) (block (e, forward)) = _
    rw [split_weight, triangle_weights]; simp
  have pos (e : Perm V) : weight M (e.sumCongr forward.symm) = weight A e := by
    change weight (Matrix.fromBlocks A B 0 triangle) (block (e, forward.symm)) = _
    rw [split_weight, triangle_weights]; simp [hf.symm]
  refine ⟨⟨fun h ↦ ?_, ?_⟩, fun e ↦ ⟨?_, neg e, pos e⟩⟩
  · obtain ⟨⟨e, t⟩, rfl⟩ := of_nonzero A B s h
    change weight (Matrix.fromBlocks A B 0 triangle) (block (e, t)) ≠ 0 at h
    rw [split_weight, triangle_weights] at h
    refine ⟨e, left_ne_zero_of_mul h, ?_⟩
    by_cases ht : t = forward
    · subst t; exact Or.inl rfl
    · by_cases hr : t = forward.symm
      · subst t; exact Or.inr rfl
      · simp [ht, hr] at h
  · rintro ⟨e, he, rfl | rfl⟩
    · change weight M (e.sumCongr forward) ≠ 0; rw [neg e]; exact neg_ne_zero.mpr he
    · change weight M (e.sumCongr forward.symm) ≠ 0; rw [pos e]; exact he
  · intro he
    have := congrArg (fun u : Perm (V ⊕ Fin 3) ↦ u (.inr 0)) he
    exact (by decide : (finRotate 3) 0 ≠ (finRotate 3).symm 0) (Sum.inr.inj this)

/-- **Adjoining the signed triangle annihilates the permanent.**
For every finite integer-weighted directed graph, even the empty graph, the permanent after
adjoining the triangle is zero. Arbitrary arcs directed from the old graph into the triangle are
harmless provided there are no return arcs. No sign assumption on the old weights is required.

Source: Arora and Barak, 8 January 2007 draft, Example 9.9 and Figure 9.2, pp. 175–176,
<https://theory.cs.princeton.edu/complexity/book.pdf>. The zero permanent for every exterior is
the source's conclusion; the proof sums all permutation weights with the one-way extension. -/
theorem permanent_zero [DecidableEq V] (A : Matrix V V ℤ) (B : Matrix V (Fin 3) ℤ) :
    (Matrix.fromBlocks A B 0 triangle).permanent = 0 := by
  classical
  let M := Matrix.fromBlocks A B 0 triangle
  let emb : Perm V × Perm (Fin 3) ↪ Perm (V ⊕ Fin 3) :=
    ⟨block, Equiv.Perm.sumCongrHom_injective⟩
  rw [permanent_row]
  change ∑ s, weight M s = _
  rw [← sum_subset (subset_univ (univ.map emb)) (fun s _ hs ↦ ?_)]
  · rw [sum_map, Fintype.sum_prod_type]
    have ht : ∑ t, weight triangle t = 0 := by rw [← permanent_row]; decide
    change (∑ e, ∑ t, weight (Matrix.fromBlocks A B 0 triangle) (block (e, t))) = 0
    simp_rw [split_weight, ← mul_sum, ht, mul_zero, sum_const_zero]
  · contrapose! hs; obtain ⟨e, rfl⟩ := of_nonzero A B s hs
    exact mem_map.mpr ⟨e, mem_univ _, rfl⟩

end ComplexityTheory.SignedTriangle

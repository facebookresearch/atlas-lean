/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Matrix.Defs
public import Mathlib.Logic.Relation
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs
import Mathlib.Logic.Equiv.Set

/-!
# Irreducibility of matrix support

For a real or complex square matrix, irreducibility in the sense of its nonzero support means
that its directed support is strongly connected. This is equivalent to having an edge out of
every nonempty proper set of indices, or to not being block upper triangular after a simultaneous
relabeling into two nonempty blocks. It holds when every off-diagonal entry is nonzero or there
is at most one index, and a matrix has it iff its transpose does. Only zero is needed on the
entries. A matrix that is irreducible in Mathlib's sense (`Matrix.IsIrreducible`: nonnegative,
with a strongly connected quiver of positive entries) is support-irreducible.

## References

* J. W. Demmel, Math 221 (Fall 2024), Lecture 12, definition before Theorem 2,
  <https://people.eecs.berkeley.edu/~demmel/ma221_Fall24/Lectures/Lecture_12.txt>.
* Y. Saad, *Iterative Methods for Sparse Linear Systems*, 2nd ed., SIAM, 2003, §4.2.3,
  proof of Theorem 4.7, <https://www-users.cse.umn.edu/~saad/IterMethBook_2ndEd.pdf>.
-/

@[expose] public section

namespace MetaMathlibExt.Matrix

open Relation

universe u

variable {ι : Type u} {R : Type*} [Zero R]

/-- A matrix is support-irreducible if each index can reach every other index by following
nonzero off-diagonal entries from row to column. Reachability includes paths of length zero,
so this holds for all one-index matrices (including zero), and vacuously on an empty index type.
Unlike Mathlib's `Matrix.IsIrreducible`, this does not require nonnegative entries or positive
path lengths. -/
def IsSupportIrreducible (A : Matrix ι ι R) : Prop :=
  ∀ i j, ReflTransGen (fun k l ↦ k ≠ l ∧ A k l ≠ 0) i j

/-- A relation suffices for support irreducibility if every index can reach every other along
its directed steps, and each step `i → j` joins distinct indices with `A i j ≠ 0`.
In particular, the adjacency of a connected mesh suffices when every mesh edge has nonzero
matrix entries in both directions. -/
theorem IsSupportIrreducible.of_reachable {A : Matrix ι ι R} {r : ι → ι → Prop}
    (hreach : ∀ i j, ReflTransGen r i j)
    (hentry : ∀ ⦃i j⦄, r i j → i ≠ j ∧ A i j ≠ 0) : IsSupportIrreducible A := by
  intro i j
  induction hreach i j with
  | refl => exact .refl
  | tail _ h ih => exact ih.tail (hentry h)

/-- **Support irreducibility from nonzero off-diagonal entries.** A square matrix `A`, with entries
in any type with a zero, whose off-diagonal entries `A i j`, `i ≠ j`, are all nonzero is
support-irreducible.

Source: derived here from `IsSupportIrreducible.of_reachable` (two distinct indices are joined by
one step). -/
theorem IsSupportIrreducible.of_forall_ne_zero {A : Matrix ι ι R}
    (hA : ∀ i j, i ≠ j → A i j ≠ 0) : IsSupportIrreducible A := by
  classical
  refine .of_reachable (r := fun i j => i ≠ j) (fun i j => ?_) fun i j h => ⟨h, hA i j h⟩
  by_cases h : i = j
  · exact h ▸ .refl
  · exact .single h

/-- **Support irreducibility on at most one index.** Every square matrix `A`, with entries in any
type with a zero, on an index type with at most one element is support-irreducible.

Source: derived here. -/
theorem IsSupportIrreducible.of_subsingleton [Subsingleton ι] (A : Matrix ι ι R) :
    IsSupportIrreducible A := fun i j =>
  Subsingleton.elim i j ▸ .refl

/-- **Support irreducibility passes to the transpose.** If a square matrix `A`, with entries in
any type with a zero, is support-irreducible, then so is its transpose `Aᵀ`.

Source: derived here (reverse every path). -/
theorem IsSupportIrreducible.transpose {A : Matrix ι ι R} (hA : IsSupportIrreducible A) :
    IsSupportIrreducible A.transpose := by
  intro i j
  refine ReflTransGen.mono ?_ i j (reflTransGen_swap.2 (hA j i))
  intro k l hkl
  exact ⟨Ne.symm hkl.1, hkl.2⟩

/-- **Support irreducibility of the transpose.** A square matrix `A`, with entries in any type
with a zero, is support-irreducible iff its transpose `Aᵀ` is.

Source: derived here from `IsSupportIrreducible.transpose`, applied to `A` and to `Aᵀ`. -/
theorem isSupportIrreducible_transpose_iff {A : Matrix ι ι R} :
    IsSupportIrreducible A.transpose ↔ IsSupportIrreducible A :=
  ⟨fun h => h.transpose, fun h => h.transpose⟩

/-- Every cut with nonempty top `s` and nonempty bottom `sᶜ` has a nonzero entry whose row is
in the bottom and whose column is in the top, exactly when the matrix is support-irreducible. -/
theorem isSupportIrreducible_iff_cut (A : Matrix ι ι R) : IsSupportIrreducible A ↔
    ∀ s : Set ι, s.Nonempty → sᶜ.Nonempty → ∃ i ∉ s, ∃ j ∈ s, A i j ≠ 0 := by
  classical
  constructor
  · intro h s ⟨j, hj⟩ ⟨i, hi⟩
    by_contra hcross
    have stay (k l : ι) (hk : k ∉ s) (hkl : k ≠ l ∧ A k l ≠ 0) : l ∉ s :=
      fun hl ↦ hcross ⟨k, hk, l, hl, hkl.2⟩
    have path_stays {k : ι} (p : ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k) : k ∉ s := by
      induction p with
      | refl => exact hi
      | tail _ hkl ih => exact stay _ _ ih hkl
    exact path_stays (h i j) hj
  · intro h i j
    by_contra hj
    let s : Set ι := {k | ¬ ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k}
    have hi : i ∉ s := fun hn ↦ hn .refl
    obtain ⟨k, hk, l, hl, hkl⟩ := h s ⟨j, hj⟩ ⟨i, hi⟩
    have hne : k ≠ l := fun e ↦ hk (e ▸ hl)
    have hpath : ReflTransGen (fun x y ↦ x ≠ y ∧ A x y ≠ 0) i k := not_not.mp hk
    exact hl (hpath.tail ⟨hne, hkl⟩)

/-- A matrix is support-irreducible exactly when no simultaneous row and column relabeling
into two nonempty blocks has a zero lower off-diagonal block. The left summand indexes the
top block and the right summand indexes the bottom block. Both are finite when `ι` is finite. -/
theorem isSupportIrreducible_iff_no_zero_lower_block (A : Matrix ι ι R) :
    IsSupportIrreducible A ↔ ¬ ∃ top bottom : Type u,
      Nonempty top ∧ Nonempty bottom ∧ ∃ e : top ⊕ bottom ≃ ι,
        A.submatrix (e ∘ Sum.inr) (e ∘ Sum.inl) = 0 := by
  classical
  rw [isSupportIrreducible_iff_cut]
  constructor
  · rintro h ⟨top, bottom, ⟨a⟩, ⟨b⟩, e, hz⟩
    let s : Set ι := Set.range (e ∘ Sum.inl)
    have not_mem (b' : bottom) : e (Sum.inr b') ∉ s := by
      rintro ⟨a', ha'⟩
      cases e.injective ha'
    obtain ⟨i, hi, j, ⟨a', rfl⟩, hij⟩ := h s ⟨_, a, rfl⟩ ⟨_, not_mem b⟩
    rcases e.surjective i with ⟨a₀ | b₀, rfl⟩
    · exact hi ⟨a₀, rfl⟩
    · exact hij (congr_fun (congr_fun hz b₀) a')
  · intro h s hs hsc
    by_contra hcross
    apply h
    obtain ⟨a, ha⟩ := hs
    obtain ⟨b, hb⟩ := hsc
    refine ⟨s, (sᶜ : Set ι), ⟨⟨a, ha⟩⟩, ⟨⟨b, hb⟩⟩, Equiv.Set.sumCompl s, ?_⟩
    apply Matrix.ext
    intro i j
    change A i.val j.val = 0
    by_contra hij
    exact hcross ⟨i.val, i.property, j.val, j.property, hij⟩

section OrderedRing

variable {R : Type*} [Ring R] [LinearOrder R]

/-- **Irreducible nonnegative matrices are support-irreducible.** If the square matrix `A`, with
entries in a linearly ordered ring, is irreducible in Mathlib's sense (nonnegative entries and a
strongly connected quiver of positive entries), then every index reaches every other index by
following nonzero off-diagonal entries from row to column.

Source: derived here. -/
theorem _root_.Matrix.IsIrreducible.isSupportIrreducible {A : Matrix ι ι R}
    (hA : A.IsIrreducible) : IsSupportIrreducible A := by
  intro i j
  let : Quiver ι := Matrix.toQuiver A
  obtain ⟨p, -⟩ := hA.connected i j
  induction p with
  | nil => exact .refl
  | @cons b c _ e ih =>
    by_cases hbc : b = c
    · exact hbc ▸ ih
    · exact ih.tail ⟨hbc, e.down.ne'⟩

end OrderedRing

end MetaMathlibExt.Matrix

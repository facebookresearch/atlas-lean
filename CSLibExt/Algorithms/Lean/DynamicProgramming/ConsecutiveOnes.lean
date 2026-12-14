/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Traceback
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.List.OfFn

/-!
# Counting column permutations with the consecutive-ones property

A column permutation maps a new position to the original column placed there. One
permutation must work for all rows simultaneously. No entries may be changed; this is
recognition and counting on the original matrix, not augmentation or submatrix selection.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset List.OneBlock
variable {m n : ℕ}

/-- **Ones of each original row**, as sets of original column IDs.

Source: support representation of the consecutive-subset problem. -/
@[expose] def supports (A : Fin m → Fin n → Bool) :=
  List.ofFn (fun r => univ.filter (fun c => A r c))

/-- **The literal positional requirement for a proposed column permutation.** Between
two ones of any row every intervening position must also be a one. Empty rows and rows
with one marked position satisfy the requirement automatically.

Source: the `HasConsecutiveOnes` predicate in namespace
`MetaMathlibExt.Complexity.NPComplete.ConsecutiveOnesMatrixAugmentation`, with no matrix edits. -/
@[expose] def Accepts (A : Fin m → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :=
  ∀ r i j k, i ≤ j → j ≤ k → A r (σ i) = true → A r (σ k) = true → A r (σ j) = true

private theorem positions (P : Fin n → Prop) (σ : Equiv.Perm (Fin n)) :
    Block P (List.ofFn σ) ↔ ∀ i j k, i ≤ j → j ≤ k → P (σ i) → P (σ k) → P (σ j) := by
  rw [block_iff]; simp only [Fin.forall_iff,List.length_ofFn,List.get_ofFn,Fin.cast_mk,Fin.mk_le_mk]

/-- **A permutation's column list is a valid complete suffix iff its permuted matrix
has consecutive ones in every row.** The direction is position-to-original-column,
not its inverse.

Source: `List.OneBlock.block_iff` applied to the original Boolean matrix. -/
theorem valid_order (A : Fin m → Fin n → Bool) (σ : Equiv.Perm (Fin n)) :
    Valid (supports A) univ (List.ofFn σ) ↔ Accepts A σ := by
  have ids : (List.ofFn σ).toFinset = univ := by ext x; simp [List.mem_ofFn,σ.surjective x]
  simp only [Valid,List.nodup_ofFn_ofInjective σ.injective,ids,Residual,Started,mem_univ,
    not_true_eq_false,and_false,false_implies,true_and,and_true,exists_false,List.mem_ofFn,supports]
  constructor
  · intro all r; have h := all _ (by exact ⟨r,rfl⟩)
    simpa using (positions _ σ).mp h
  · intro h R mr; obtain ⟨r,rfl⟩ := mr; apply (positions _ σ).mpr; simpa using h r

/-- **Every complete original-ID list represents a column permutation.** Surjectivity
requires that no original column is omitted; injectivity uses no repeated positions.

Source: list lookup on a complete duplicate-free list. -/
theorem exists_order {l : List (Fin n)} (nd : l.Nodup) (ids : l.toFinset = univ) :
    ∃ σ : Equiv.Perm (Fin n), List.ofFn σ = l := by
  have size : l.length = n := by rw [← List.toFinset_card_of_nodup nd,ids]; simp
  let f := fun i : Fin n => l.get (Fin.cast size.symm i)
  have inject : Function.Injective f := by
    intro i j e; have same := nd.get_inj_iff.mp e
    exact Fin.ext (congrArg (fun a : Fin l.length => a.val) same)
  let σ := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inject)
  refine ⟨σ,?_⟩; apply List.ext_getElem
  · simp [size]
  · intro i hi hl; simp [List.getElem_ofFn,σ,f]

/-- **Return the exact count and one order when one exists.** The count is over
original labeled columns. Even if all rows are empty, distinct column permutations
are still distinct answers. A zero count is accompanied by no witness.

Source: subset-count table and positive-branch traceback proved here. -/
@[expose] def solve (A : Fin m → Fin n → Bool) :=
  let rows := supports A; let B := build rows n
  (count B univ,trace rows B n univ)

open Classical in
/-- **Exact cardinality, recognition and witness on the positional matrix predicate.**
The result counts permutations `σ : Equiv.Perm (Fin n)` themselves, not a quotient by
identical rows or columns, and returns an actual positional reading of such a permutation.

Source: finite bijection between accepting permutations and valid column lists proved here. -/
theorem solve_spec (A : Fin m → Fin n → Bool) :
    (solve A).1 = (univ.filter (Accepts A)).card ∧
      ((solve A).2.isSome ↔ ∃ σ, Accepts A σ) ∧ ∀ l, (solve A).2 = some l →
        ∃ σ : Equiv.Perm (Fin n), List.ofFn σ = l ∧ Accepts A σ := by
  let rows := supports A; let F := family rows univ
  have equiv {l} : l ∈ F ↔ ∃ σ : Equiv.Perm (Fin n), List.ofFn σ = l ∧ Accepts A σ := by
    rw [mem_family]; constructor
    · intro h; obtain ⟨σ,rfl⟩ := exists_order h.1 h.2.1; exact ⟨σ,rfl,(valid_order ..).mp h⟩
    · rintro ⟨σ,rfl,h⟩; exact (valid_order ..).mpr h
  let G := univ.filter (Accepts A)
  have e : G.image (fun σ : Equiv.Perm (Fin n) => List.ofFn σ) = F := by
    ext l; simp only [mem_image,equiv,G,mem_filter,mem_univ,true_and]; grind
  have inj : Function.Injective (fun σ : Equiv.Perm (Fin n) => List.ofFn σ) := by
    intro a b eq; exact Equiv.ext (congrFun (List.ofFn_injective eq))
  have t := trace_spec rows univ; simp only [card_univ,Fintype.card_fin] at t
  have card : F.card = G.card := by rw [← e,card_image_of_injective _ inj]
  refine ⟨(count_correct rows n univ (by simp)).trans card,?_,?_⟩
  · change (trace rows (build rows n) n univ).isSome ↔ _
    rw [t.1]; constructor
    · rintro ⟨l,h⟩; obtain ⟨σ,_,ok⟩ := equiv.mp ((mem_family ..).mpr h); exact ⟨σ,ok⟩
    · rintro ⟨σ,h⟩; exact ⟨_,(valid_order ..).mpr h⟩
  · intro l ret; exact equiv.mp ((mem_family ..).mpr (t.2 l ret))

end Cslib.Algorithms.Lean.ConsecutiveOnes

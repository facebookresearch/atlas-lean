/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.ConsecutiveOnes.Boundary
public import Mathlib.Data.List.Permutation
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card

/-!
# Counting admissible suffixes without counting orders twice

For the proof only, define the finite family of valid permutations of the remaining
columns. Different first-column choices have disjoint images. This gives an exact sum
of predecessor counts, even with repeated rows or indistinguishable column patterns.
The executable table does not build this reference family.
-/

public section
namespace Cslib.Algorithms.Lean.ConsecutiveOnes
open Finset
variable {n : ℕ}

open Classical in
/-- **Reference family of valid suffix orders.** This specification by permutations is
used to prove counting and reconstruction, not as the recognition algorithm.

Source: finite-set semantics for the boundary recurrence proved here. -/
noncomputable def family (rows : List (Finset (Fin n))) (T : Finset (Fin n)) :=
  T.sort.permutations.toFinset.filter (Valid rows T)

/-- **Membership in the reference family is exactly suffix validity.**

Source: `List.mem_permutations` and equality of the underlying candidate sets. -/
theorem mem_family (rows : List (Finset (Fin n))) (T l) : l ∈ family rows T ↔ Valid rows T l := by
  classical
  rw [family,mem_filter]; constructor
  · exact And.right
  · intro h; refine ⟨List.mem_toFinset.mpr (List.mem_permutations.mpr ?_),h⟩
    apply (List.perm_ext_iff_of_nodup h.1 (T.sort_nodup (· ≤ ·))).mpr
    intro a; rw [Finset.mem_sort,← h.2.1,List.mem_toFinset]

/-- **There is exactly one empty completion.** No rows and no columns do not yield an
empty family: the empty order itself is a witness.

Source: `valid_empty` and the reference permutation family. -/
theorem family_empty (rows : List (Finset (Fin n))) : family rows ∅ = {[]} := by
  ext l; simp [mem_family,valid_empty]

/-- **First-column branch for a candidate in the remaining set.** A candidate in `T` that
fails the row test contributes no orders. The raw function does not check membership in `T`;
`family_union` takes its union only over columns that do belong to `T`.

Source: disjoint first-choice decomposition of candidate orders. -/
noncomputable def branch (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (x : Fin n) :=
  if Allows rows T x then (family rows (T.erase x)).image (List.cons x) else ∅

private theorem mem_branch {rows : List (Finset (Fin n))} {T x l} : l ∈ branch rows T x ↔
    Allows rows T x ∧ ∃ q, q ∈ family rows (T.erase x) ∧ x::q = l := by
  by_cases h : Allows rows T x <;> simp [branch,h]

/-- **Exact split of every nonterminal family by its first column.** The sets on the
right do not conflate two different original IDs even if all their row entries agree.

Source: first-column recurrence `valid_cons` proved here. -/
theorem family_union (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (ne : T.Nonempty) :
    family rows T = T.biUnion (branch rows T) := by
  ext l; rw [mem_family,mem_biUnion]; constructor
  · intro ok; cases l with
    | nil =>
      have eq := ok.2.1; simp only [List.toFinset_nil] at eq; exact (ne.ne_empty eq.symm).elim
    | cons x q => obtain ⟨m,allowed,rest⟩ := (valid_cons ..).mp ok
                  exact ⟨x,m,mem_branch.mpr ⟨allowed,q,(mem_family ..).mpr rest,rfl⟩⟩
  · rintro ⟨x,m,b⟩; obtain ⟨allow,q,member,rfl⟩ := mem_branch.mp b
    exact (valid_cons ..).mpr ⟨m,allow,(mem_family ..).mp member⟩

/-- **Accumulate counts from admissible next columns.** Only counts for proper subsets
are read. On the empty set the terminal count is supplied separately.

Source: exact disjoint sum over the first original column, proved here. -/
@[expose] def addBranches (rows : List (Finset (Fin n))) (T : Finset (Fin n))
    (prev : Finset (Fin n) → ℕ) :=
  ∑ x ∈ T, if Allows rows T x then prev (T.erase x) else 0

/-- **The sum recurrence counts distinct valid orders, not just viable prefix sets.**
Equal column patterns do not reduce multiplicity: the permutations concern original IDs.

Source: disjoint branch cardinality and injectivity of prepending one fixed ID. -/
theorem addBranches_card (rows : List (Finset (Fin n))) (T : Finset (Fin n)) (ne : T.Nonempty)
    (prev) (ih : ∀ x ∈ T, prev (T.erase x) = (family rows (T.erase x)).card) :
    addBranches rows T prev = (family rows T).card := by
  rw [family_union _ _ ne,card_biUnion]
  · unfold addBranches; apply sum_congr rfl; intro x m; by_cases h : Allows rows T x
    · simp [branch,h,ih _ m,card_image_of_injective _ (fun _ _ e => (List.cons.inj e).2)]
    · simp [branch,h]
  · intro a _ b _ diff; apply disjoint_left.mpr; intro l ma mb
    obtain ⟨_,p,_,rfl⟩ := mem_branch.mp ma
    obtain ⟨_,q,_,eq⟩ := mem_branch.mp mb; exact diff (List.cons.inj eq).1.symm

end Cslib.Algorithms.Lean.ConsecutiveOnes

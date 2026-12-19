/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.List.Sublists
public import Mathlib.Data.List.MinMax
import Mathlib.Tactic.Tauto

/-!
# Maximum zero-sum partitions of labeled balances

A block must be nonempty, but equal integer balances at different accounts are not identified.
The subset table stores an attaining list of disjoint blocks, not just a count. At size $k$,
removing any eligible first block gives a strictly smaller zero-sum remainder already in the table.
-/

public section

namespace Cslib.Algorithms.Lean.FewestSettlementTransfers

open Finset

variable {V : Type*} [DecidableEq V]

/-- **A partition into nonempty zero-sum blocks.** Each listed block is taken from the
uncovered accounts and has zero total balance. At the end no account remains uncovered.
Thus each account in the specified set occurs exactly once, even if it has balance zero.
The solver applies this more general predicate to the nonzero support.

Source: C. Pătcaş, [§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6), for the
partition of the nonzero-balance accounts. -/
@[expose] def Balanced (b : V → ℤ) (S : Finset V) : List (Finset V) → Prop
  | [] => S = ∅
  | A :: rest => A.Nonempty ∧ A ⊆ S ∧ ∑ v ∈ A, b v = 0 ∧ Balanced b (S \ A) rest

/-- **Block count cannot exceed account count.** Each block takes at least one previously
unused account.

Source: the disjoint nonempty partition in Pătcaş,
[§3.3, p. 197](https://arxiv.org/pdf/1111.3663v1#page=6). -/
theorem Balanced.length_le {b : V → ℤ} {S : Finset V} {parts} (h : Balanced b S parts) :
    parts.length ≤ S.card := by
  induction parts generalizing S with
  | nil => simp
  | cons A rest ih =>
    obtain ⟨ne,sub,_,valid⟩ := h; have a := ih valid; rw [card_sdiff_of_subset sub] at a
    have := card_pos.mpr ne; have := card_le_card sub; simp only [List.length_cons]; omega

/-- **A partition depends only on balances in its support.** Changing balances outside
the specified account set leaves every partition of it valid.

Source: deduced here from the disjoint-block criterion of Pătcaş,
[§3.3](https://arxiv.org/pdf/1111.3663v1#page=6). -/
theorem Balanced.congr {b c : V → ℤ} {S : Finset V} {parts} (h : Balanced b S parts)
    (agree : ∀ x ∈ S, b x = c x) : Balanced c S parts := by
  induction parts generalizing S with
  | nil => exact h
  | cons A rest ih =>
    obtain ⟨ne,sub,zero,valid⟩ := h
    exact ⟨ne,sub,(sum_congr rfl (fun x hx => agree x (sub hx))).symm.trans zero,
      ih valid fun x hx => agree x (mem_sdiff.mp hx).1⟩

private def zeroSets (b : V → ℤ) (xs : List V) :=
  (xs.sublists.map List.toFinset).filter (fun A => decide (∑ v ∈ A, b v = 0))

private theorem in_zeroSets {b : V → ℤ} {xs : List V} {A : Finset V} :
    A ∈ zeroSets b xs ↔ A ⊆ xs.toFinset ∧ ∑ v ∈ A, b v = 0 := by
  simp only [zeroSets,List.mem_filter,List.mem_map,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨l,hl,rfl⟩,zero⟩; exact ⟨fun x hx => List.mem_toFinset.mpr
      ((List.mem_sublists.mp hl).subset (List.mem_toFinset.mp hx)),zero⟩
  · rintro ⟨sub,zero⟩; refine ⟨⟨xs.filter (fun x => decide (x ∈ A)),
      List.mem_sublists.mpr (List.filter_sublist ..),?_⟩,zero⟩
    ext x; simp only [List.mem_toFinset,List.mem_filter,decide_eq_true_eq]; exact
      ⟨And.right,fun hx => ⟨List.mem_toFinset.mp (sub hx),hx⟩⟩

private abbrev Rows (V : Type*) := List (Finset V × List (Finset V))

private def readRow (rows : Rows V) (S : Finset V) := (rows.lookup S).getD []

private theorem read_map (sets : List (Finset V)) (f : Finset V → List (Finset V)) (S : Finset V)
    (mem : S ∈ sets) : readRow (sets.map fun A => (A,f A)) S = f S := by
  induction sets with
  | nil => simp at mem
  | cons A sets ih =>
    by_cases e : S = A
    · subst S; simp [readRow]
    · have next := ih ((List.mem_cons.mp mem).resolve_left e)
      have miss : (S == A) = false := beq_eq_false_iff_ne.mpr e
      simpa [readRow,List.lookup,miss] using next

private def candidates (sets : List (Finset V)) (prev : Rows V) (S : Finset V) :=
  (sets.filter (fun A => decide (A.Nonempty ∧ A ⊆ S))).map fun A => A :: readRow prev (S \ A)

private def largest (options : List (List (Finset V))) := (options.maxOn? List.length).getD []

private def layers (sets : List (Finset V)) : ℕ → Rows V
  | 0 => sets.map fun S => (S,[])
  | k+1 =>
    let prev := layers sets k
    sets.map fun S => (S,if S.card = k+1 then largest (candidates sets prev S) else readRow prev S)

private def Optimal (b : V → ℤ) (S : Finset V) (parts : List (Finset V)) :=
  Balanced b S parts ∧ ∀ p, Balanced b S p → p.length ≤ parts.length

private theorem layer_ok (b : V → ℤ) (xs : List V) (k : ℕ) (S : Finset V)
    (mem : S ∈ zeroSets b xs) (small : S.card ≤ k) :
    Optimal b S (readRow (layers (zeroSets b xs) k) S) := by
  induction k generalizing S with
  | zero =>
    simp only [layers,read_map _ _ _ mem]; have empty : S = ∅ := card_eq_zero.mp (by omega)
    exact ⟨empty,fun p h => by have := h.length_le; simp_all⟩
  | succ k ih =>
    simp only [layers,read_map _ _ _ mem]; split
    next exactSize =>
      let Z := zeroSets b xs; let prev := layers Z k; let opts := candidates Z prev S
      have nz : S.Nonempty := card_pos.mp (by omega)
      have non : opts ≠ [] := List.ne_nil_of_mem (show S :: readRow prev (S \ S) ∈ opts from
        List.mem_map.mpr ⟨S,List.mem_filter.mpr ⟨mem,by simp [nz]⟩,rfl⟩)
      have pick : largest opts = opts.maxOn List.length non := by
        simp [largest,List.maxOn?_eq_some_maxOn non]
      change Optimal b S (largest opts); rw [pick]
      have rest {A : Finset V} (ne : A.Nonempty) (aS : A ⊆ S) (zero : ∑ v ∈ A, b v = 0) :
          Optimal b (S \ A) (readRow prev (S \ A)) := by
        obtain ⟨sub,total⟩ := in_zeroSets.mp mem
        have z : ∑ v ∈ S \ A, b v = 0 := by have h := sum_sdiff aS (f := b); omega
        have pos := card_pos.mpr ne; have le := card_le_card aS
        exact ih _ (in_zeroSets.mpr ⟨sdiff_subset.trans sub,z⟩)
          (by rw [card_sdiff_of_subset aS]; omega)
      constructor
      · obtain ⟨A,hm,eq⟩ := List.mem_map.mp (show opts.maxOn List.length non ∈ opts from
          List.maxOn_mem ..)
        obtain ⟨z,h⟩ := List.mem_filter.mp hm; obtain ⟨ne,sub⟩ := of_decide_eq_true h
        have zero := (in_zeroSets.mp z).2; rw [← eq]; exact ⟨ne,sub,zero,(rest ne sub zero).1⟩
      · intro p hp; cases p with
        | nil => simp
        | cons A p =>
          obtain ⟨ne,sub,zero,valid⟩ := hp
          have am : A ∈ Z := in_zeroSets.mpr ⟨sub.trans (in_zeroSets.mp mem).1,zero⟩
          have cand : A :: readRow prev (S \ A) ∈ opts := List.mem_map.mpr
            ⟨A,List.mem_filter.mpr ⟨am,by simp [ne,sub]⟩,rfl⟩
          have h := (rest ne sub zero).2 _ valid
          exact (Nat.succ_le_succ h).trans (List.le_apply_maxOn_of_mem (f := List.length) cand)
    next different => exact ih S mem (by omega)

/-- **Maximum-block partition of a zero-total set.** Given a finite set of labelled
accounts whose balances sum to zero, return a partition into as many nonempty zero-sum
blocks as possible. On a nonzero-total set there is no row for the whole input and the
lookup returns the empty list; that fallback is not a partition of a nonempty set.
The checked solver `settle` rejects a nonzero total.

Source: Pătcaş, [§3.3, pp. 197–198](https://arxiv.org/pdf/1111.3663v1#page=6), for the
zero-sum subset dynamic program. Here each choice retains an attaining partition. -/
def maxBlocks [LinearOrder V] (b : V → ℤ) (S : Finset V) : List (Finset V) :=
  let sets := zeroSets b (S.sort (· ≤ ·))
  readRow (layers sets S.card) S

/-- **The partition is complete and has maximum cardinality.** On any zero-total set,
including the empty set, every returned block is nonempty with zero sum, the blocks
partition the input, and no other such partition has more blocks.

Source: Pătcaş, [§3.3, pp. 197–198](https://arxiv.org/pdf/1111.3663v1#page=6), for the
maximum-block objective and recurrence. -/
theorem maxBlocks_spec [LinearOrder V] (b : V → ℤ) (S : Finset V) (h : ∑ x ∈ S, b x = 0) :
    Balanced b S (maxBlocks b S) ∧ ∀ p, Balanced b S p → p.length ≤ (maxBlocks b S).length := by
  apply layer_ok b (S.sort (· ≤ ·)) S.card S _ le_rfl
  exact in_zeroSets.mpr ⟨by simp,h⟩

end Cslib.Algorithms.Lean.FewestSettlementTransfers

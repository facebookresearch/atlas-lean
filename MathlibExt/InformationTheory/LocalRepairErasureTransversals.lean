/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

/-!
# Erasures hitting every local repair

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. Vadhan asks about weight
and systematic coordinates and defines randomized correction under errors. The deterministic
erasure transversal and packing statements are derived here.
-/

@[expose] public section
namespace MathlibExt.InformationTheory.LocalRepairErasureTransversals
open Submodule Finset
variable {K V I : Type*} [Field K] [AddCommGroup V] [Module K V] [Fintype I] [DecidableEq I]

/-- **Repair by a set of helpers.** Columns of a linear generator over a field determine
coordinate symbols by evaluation against a linear functional. Membership of the target
column in the span of a finite helper set gives a linear rule for recovering its value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. Problem 5.4 asks about
systematic coordinates. The setwise repair predicate here is a deterministic span condition. -/
def Repairs (g : I → V) (t : I) (A : Finset I) := g t ∈ span K (g '' (A : Set I))

/-- **A transversal for all repairs.** On a finite coordinate set, select erasures other
than the target. Every repair using only other coordinates must lose at least one member.
The target itself is regarded as already unavailable, and is not charged to the erasure set.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. The source's local
correction uses errors and randomized queries. This blocking definition is for deterministic
erasure recovery. -/
def Blocks (g : I → V) (t : I) (E : Finset I) :=
  ∀ A : Finset I, t ∉ A → Repairs (K := K) g t A → ¬Disjoint A E

omit [Fintype I] [DecidableEq I] in
/-- **Supports that obstruct every repair.** Over a field, for finitely many generator
columns, an erasure set meets every target-free repair exactly when there is a functional
nonzero at the target and zero on all other unerased columns. Its codeword and the zero
codeword are indistinguishable on the remaining helpers. This works over infinite fields too.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. The source asks about
minimum weight. The exact equivalence for all hitting sets of repairs is proved here. -/
theorem obstruction [Finite I] (g : I → V) (t : I) (E : Finset I) :
    Blocks (K := K) g t E ↔ ∃ f : Module.Dual K V, f (g t) ≠ 0 ∧
      ∀ i, i ≠ t → f (g i) ≠ 0 → i ∈ E := by
  classical
  let _ := Fintype.ofFinite I
  let S := (univ.erase t) \ E
  have abst : Blocks (K := K) g t E ↔ ¬Repairs (K := K) g t S := by
    constructor
    · intro h rep
      exact h S (by simp [S]) rep (disjoint_left.mpr (fun i hi e ↦ (mem_sdiff.mp hi).2 e))
    · intro h A ht rep dis
      apply h; apply span_mono _ rep; apply Set.image_mono; intro i hi
      exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨fun e ↦ ht (e ▸ hi),mem_univ _⟩,
        fun e ↦ disjoint_left.mp dis hi e⟩
  rw [abst]; constructor
  · intro h; obtain ⟨f,n,ker⟩ := Submodule.exists_le_ker_of_notMem h
    refine ⟨f,n,?_⟩; intro i ne nz; by_contra outside
    apply nz; exact ker (subset_span ⟨i,mem_sdiff.mpr ⟨mem_erase.mpr ⟨ne,mem_univ _⟩,outside⟩,rfl⟩)
  · rintro ⟨f,n,cover⟩ rep; apply n
    have inc : span K (g '' (S : Set I)) ≤ f.ker := by
      apply span_le.mpr; rintro _ ⟨i,hi,rfl⟩; by_contra nz
      exact (mem_sdiff.mp hi).2 (cover i (ne_of_mem_erase (mem_sdiff.mp hi).1) nz)
    exact inc rep

/-- **Exact threshold for guaranteed repair.** Over a field, repair survives every set of
at most $b$ additional helper erasures precisely when every codeword nonzero at the target
has more than $b$ nonzero helper positions. Equivalently the minimum such codeword weight,
including the target, is one more than the minimum size of a blocker. The quantified version
also covers a target column identically zero, for which no obstruction exists.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. The book connects minimum
Hamming weight to global distance. This coordinate-specific erasure threshold is derived here. -/
theorem threshold [DecidableEq K] (g : I → V) (t : I) (b : ℕ) :
    (∀ E : Finset I, E.card ≤ b → ¬Blocks (K := K) g t E) ↔
      ∀ f : Module.Dual K V, f (g t) ≠ 0 → b < #{i | i ≠ t ∧ f (g i) ≠ 0} := by
  constructor
  · intro ok f n; by_contra! small
    exact ok _ small ((obstruction g t _).mpr ⟨f,n,fun i h e ↦ by simp [h,e]⟩)
  · intro h E size bad; obtain ⟨f,n,cover⟩ := (obstruction g t E).mp bad
    have le : univ.filter (fun i ↦ i ≠ t ∧ f (g i) ≠ 0) ⊆ E := by
      intro i hi; obtain ⟨a,b⟩ := (mem_filter.mp hi).2; exact cover i a b
    exact (not_lt_of_ge (le_trans (card_le_card le) size)) (h f n)

omit [Fintype I] [DecidableEq I] in
/-- **Disjoint repair sets force large blockers.** Given a finite indexed collection of
pairwise disjoint target-free linear repair sets over a field, each erased hitting set needs
at least as many coordinates as there are repairs. This is a packing lower bound; equality
or existence of a packing of the minimum blocker size is not assumed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§5.5, Problem 5.4(2)–(4), pp. 160–161; §7.5.1, Definition 7.37, p. 243. The disjoint-set packing
consequence is derived here and is not a local-query complexity bound from the book. -/
theorem packing {J : Type*} [Fintype J] (g : I → V) (t : I) (A : J → Finset I)
    (ht : ∀ j, t ∉ A j) (hr : ∀ j, Repairs (K := K) g t (A j))
    (hd : ∀ j k, j ≠ k → Disjoint (A j) (A k)) (E : Finset I) (hE : Blocks (K := K) g t E) :
    Fintype.card J ≤ E.card := by
  classical
  have hits j : ∃ i ∈ E, i ∈ A j := by
    have b := hE (A j) (ht j) (hr j)
    obtain ⟨i,hi,he⟩ : ∃ i ∈ A j, i ∈ E := by simpa [disjoint_left,not_forall] using b
    exact ⟨i,he,hi⟩
  choose f em am using hits
  have inj : Function.Injective f := by
    intro j k eq; by_contra ne; exact disjoint_left.mp (hd j k ne) (am j) (eq ▸ am k)
  simpa using card_le_card_of_injOn f (s := univ) (t := E) (fun j _ ↦ em j) inj.injOn

end MathlibExt.InformationTheory.LocalRepairErasureTransversals

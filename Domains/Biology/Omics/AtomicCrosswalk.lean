/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Data.Fintype.Card

/-!
# Whole-count crosswalks between atomic reporting categories

The source and target types index the atoms of two fixed releases. A candidate is a relation,
not a list of mapping rows. `wholeCount` assigns the entire mass of an atom to each related
bin; `pushforward` uses the graph of a function instead.

Sources: ATLAS, *A crosswalk on atomic categories*; Lehman, Leighton and Meyer,
*Mathematics for Computer Science* (Fall 2010), §7.2.1 (relations) and §11.2.3,
Rule 11.2.2 (the sum rule). The unique-target condition is a counting convention, not
semantic identity in the sense of the W3C *SKOS Reference* (2009), §10.6.8.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.mathlibStandardSet true

namespace Domains.Biology.Omics.AtomicCrosswalk

open scoped BigOperators

variable {I K A : Type*}

/-- Every source atom has exactly one related target. Source: Lehman, Leighton and Meyer, §7.2.1. -/
def Unambiguous (M : I → K → Prop) : Prop := ∀ i, ∃! k, M i k

/-- A crosswalk is unambiguous exactly when it is the graph of a unique function.
Source: Lehman, Leighton and Meyer, §7.2.1. -/
theorem unambiguous_iff_existsUnique_graph (M : I → K → Prop) :
    Unambiguous M ↔ ∃! f : I → K, ∀ i k, M i k ↔ k = f i := by
  constructor
  · intro h
    let f (i : I) := (h i).exists.choose
    have hf (i : I) : M i (f i) := (h i).exists.choose_spec
    refine ⟨f, ?_, ?_⟩
    · intro i k
      exact ⟨fun hk => (h i).unique hk (hf i), fun e => e.symm ▸ hf i⟩
    · intro g hg
      exact funext fun i => (h i).unique ((hg i (g i)).2 rfl) (hf i)
  · rintro ⟨f, hf, _⟩ i
    exact ⟨f i, (hf i _).2 rfl, fun k hk => (hf i k).1 hk⟩

/-- The number of distinct candidate targets for `i` in a finite target release.
Source: ATLAS, *A crosswalk on atomic categories*. -/
def targetCount [Fintype K] (M : I → K → Prop) [∀ i, DecidablePred (M i)] (i : I) : ℕ :=
  (Finset.univ.filter (M i)).card

/-- An allocation is unambiguous exactly when each source has target count one.
Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem unambiguous_iff_targetCount_eq_one [Fintype K] (M : I → K → Prop)
    [∀ i, DecidablePred (M i)] : Unambiguous M ↔ ∀ i, targetCount M i = 1 := by
  classical
  unfold Unambiguous targetCount
  refine forall_congr' fun i => ?_
  rw [Finset.card_eq_one]
  constructor
  · rintro ⟨k, hk, hu⟩
    refine ⟨k, Finset.ext fun l => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨hu l, fun e => e.symm ▸ hk⟩
  · rintro ⟨k, h⟩
    have hm (l : K) : M i l ↔ l = k := by
      simpa only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] using
        (show l ∈ Finset.univ.filter (M i) ↔ l ∈ ({k} : Finset K) by rw [h])
    exact ⟨k, (hm k).2 rfl, fun l hl => (hm l).1 hl⟩

/-- Target count zero means the source is unmapped. Source: ATLAS, *A crosswalk on atomic
categories*. -/
theorem targetCount_eq_zero_iff [Fintype K] (M : I → K → Prop) [∀ i, DecidablePred (M i)]
    (i : I) : targetCount M i = 0 ↔ ∀ k, ¬ M i k := by
  simp [targetCount, Finset.filter_eq_empty_iff]

/-- Target count greater than one means two distinct targets are related to the source.
Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem one_lt_targetCount_iff [Fintype K] (M : I → K → Prop) [∀ i, DecidablePred (M i)]
    (i : I) : 1 < targetCount M i ↔ ∃ k, M i k ∧ ∃ l, M i l ∧ k ≠ l := by
  simp [targetCount, Finset.one_lt_card]

/-- The whole mass of each source atom is counted in every related target bin.
Source: ATLAS, *A crosswalk on atomic categories*. -/
def wholeCount [Fintype I] [AddCommMonoid A] (M : I → K → Prop) [∀ i, DecidablePred (M i)]
    (n : I → A) (k : K) : A := ∑ i with M i k, n i

/-- The source atoms assigned to target `k` by `f`. Source: ATLAS, *A crosswalk on atomic
categories*. -/
def sourceFiber [Fintype I] [DecidableEq K] (f : I → K) (k : K) : Finset I :=
  Finset.univ.filter fun i => f i = k

/-- The coarse histogram counts whole masses along the graph of `f`.
Source: ATLAS, *A crosswalk on atomic categories*. -/
def pushforward [Fintype I] [DecidableEq K] [AddCommMonoid A] (f : I → K) (n : I → A) : K → A :=
  wholeCount (fun i k => f i = k) n

/-- Each coarse bin is the sum of the source masses in its fiber.
Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem pushforward_eq_sum_fiber [Fintype I] [DecidableEq K] [AddCommMonoid A] (f : I → K)
    (n : I → A) (k : K) : pushforward f n k = ∑ i ∈ sourceFiber f k, n i := rfl

/-- An unused target receives zero mass. Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem pushforward_eq_zero_of_unused [Fintype I] [DecidableEq K] [AddCommMonoid A] (f : I → K)
    (n : I → A) (k : K) (hk : ∀ i, f i ≠ k) : pushforward f n k = 0 := by
  simp [pushforward_eq_sum_fiber, sourceFiber, hk]

/-- The fibers over the image are nonempty, distinct targets have disjoint fibers, and the union
of the fibers over the image is the whole source. Source: ATLAS, *A crosswalk on atomic
categories*. -/
theorem fibers_partition [Fintype I] [DecidableEq I] [DecidableEq K] (f : I → K) :
    (∀ k ∈ Finset.univ.image f, (sourceFiber f k).Nonempty) ∧
    Pairwise (fun k l => Disjoint (sourceFiber f k) (sourceFiber f l)) ∧
    (Finset.univ.image f).biUnion (sourceFiber f) = Finset.univ := by
  have mem (i : I) (k : K) : i ∈ sourceFiber f k ↔ f i = k := by simp [sourceFiber]
  refine ⟨?_, ?_, Finset.eq_univ_of_forall fun i => ?_⟩
  · intro k hk
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hk
    exact ⟨i, (mem i _).2 rfl⟩
  · intro k l hkl
    exact Finset.disjoint_left.mpr fun i hik hil => hkl (((mem i k).1 hik).symm.trans
      ((mem i l).1 hil))
  · exact Finset.mem_biUnion.mpr ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩,
      (mem i _).2 rfl⟩

/-- Summing the coarse histogram over the finite target release preserves total mass.
Source: generalises Lehman, Leighton and Meyer, §11.2.3, Rule 11.2.2 (the Sum Rule: the size of a
union of disjoint finite sets is the sum of their sizes) from sizes to masses summed over the
fibers of $f$. -/
theorem sum_pushforward [Fintype I] [Fintype K] [DecidableEq K] [AddCommMonoid A]
    (f : I → K) (n : I → A) : ∑ k, pushforward f n k = ∑ i, n i := by
  change (∑ k, ∑ i with f i = k, n i) = ∑ i, n i
  apply Finset.sum_fiberwise_of_maps_to
  exact fun i _ => Finset.mem_univ (f i)

/-- In a one-atom example with the two Boolean targets, the empty crosswalk leaves the atom of
mass one unmapped: its target count is zero, the source total is one and the coarse total is zero.
Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem unmapped_loses_mass :
    let M : Unit → Bool → Prop := fun _ _ => False
    let n : Unit → ℕ := fun _ => 1
    targetCount M () = 0 ∧ (∑ i, n i) = 1 ∧ (∑ k, wholeCount M n k) = 0 := by decide

/-- In a one-atom example with the two Boolean targets, relating the atom of mass one to both
targets gives target count two, source total one and coarse total two.
Source: ATLAS, *A crosswalk on atomic categories*. -/
theorem ambiguous_doubles_mass :
    let M : Unit → Bool → Prop := fun _ _ => True
    let n : Unit → ℕ := fun _ => 1
    targetCount M () = 2 ∧ (∑ i, n i) = 1 ∧ (∑ k, wholeCount M n k) = 2 := by decide

end Domains.Biology.Omics.AtomicCrosswalk

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Lean.DynamicProgramming.CommonPartition.Optimality

/-!
# Independent witness replay and an obstruction for unrelated strings

Verify the cuts and occurrence permutation directly without searching for an optimum.
When the two input strings are not anagrams, return a letter whose multiplicities
differ. This rules out any common partition, regardless of block budget.
-/

public section
namespace Cslib.Algorithms.Lean.CommonPartition
open List.WordTiling MetaMathlibExt.Complexity.NPComplete.MinimumCommonStringPartition

/-- **Verify the specified block count, the target tiling, and the source assignment
of each original target occurrence.** This certifies attainment, not minimality alone.

Source: direct verifier for the normalized occurrence witness. -/
def verify (A B : List ℕ) (k : ℕ) (w : Witness) :=
  @decide (Represents A B w ∧ w.target.length = k) (by unfold Represents Tiles; infer_instance)

/-- **Direct witness verification is equivalent to the literal cut and occurrence
requirements**, even when several blocks have identical spellings.

Source: verifier specification by unfolding the checked conditions. -/
theorem verify_iff {A B k w} : verify A B k w ↔ Represents A B w ∧ w.target.length = k := by
  simp [verify]

/-- **An actual differing letter with its two occurrence counts**, if one exists.
Only letters present in one of the two strings need to be checked.

Source: relatedness condition in Goldstein–Kolman–Zheng (2005), §1 p. 2. -/
@[expose] def imbalance (A B : List ℕ) :=
  ((A++B).find? (fun x => A.count x != B.count x)).map (fun x => (x,A.count x,B.count x))

/-- **The solver fails exactly when the imbalance checker finds an obstruction.**
A reported certificate contains the actual counts of the same letter, not merely a
failed internal subset state. Budget rejection for two anagrams is separate.

Source: `List.perm_iff_count` and full-input success of `solve`. -/
theorem imbalance_spec (A B : List ℕ) : (imbalance A B = none ↔ (solve A B).isSome) ∧
    ∀ x a b, imbalance A B = some (x,a,b) → A.count x = a ∧ B.count x = b ∧ a ≠ b := by
  rw [(solve_spec A B).1]; constructor
  · simp only [imbalance,Option.map_eq_none_iff,List.find?_eq_none,List.mem_append,
      bne_iff_ne,not_not,List.perm_iff_count]; constructor
    · intro h x; by_cases m : x ∈ A ∨ x ∈ B
      · exact h x m
      · simp only [not_or] at m
        simp [List.count_eq_zero_of_not_mem m.1,List.count_eq_zero_of_not_mem m.2]
    · exact fun h x _ => h x
  · intro x a b h; obtain ⟨y,found,eq⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨rfl,rfl,rfl⟩ := Prod.mk.inj eq; have ok := List.find?_some found; simpa using ok

/-- **The existing bit-level MCSP decision on a decoded instance is exactly the budget
test on the returned optimum.** Successful matching already implies relatedness.

Source: repository `minimumCommonStringPartitionDec`, unchanged. -/
theorem decision_iff {bits A B K} (decoded : MetaMathlibExt.BitstringEncoding.bitDecode
    (α := MinimumCommonStringPartitionInstance) bits = some (A, B, K)) :
    minimumCommonStringPartitionDec bits ↔
      ∃ k w, solve A B = some (k,w) ∧ k ≤ K := by
  classical
  simp only [minimumCommonStringPartitionDec,decoded,decide_eq_true_eq]; rw [← budget_iff]
  constructor
  · exact And.right
  · rintro ⟨k,w,ret,le⟩
    exact ⟨(solve_spec ..).1.mp (Option.isSome_iff_exists.mpr ⟨_,ret⟩),k,w,ret,le⟩

end Cslib.Algorithms.Lean.CommonPartition

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinPacking
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List

/-!
# Packings and the volume bound

A packing preserves item sizes with multiplicity and respects each bin's capacity. If every
item fits individually, the minimum number of bins exists, including at capacity zero. The
sum of the item sizes is bounded by the capacity times the number of bins; when the capacity
is positive, rounding the quotient up gives a lower bound on the bin count. Two bins are
jointly overfull when even their combined contents cannot fit in one bin.

## References

* David P. Williamson and David B. Shmoys, *The Design of Approximation Algorithms*,
  Cambridge University Press, 2011, §3.3, pp. 73–74. We use natural item sizes and an
  arbitrary natural capacity in place of the book's positive sizes and unit capacity;
  the volume argument needs only the per-bin load constraint.
-/

public section

namespace Cslib.Algorithms.Lean.Online.BinPacking

open MetaMathlibExt.Complexity.NPComplete.BinPacking (BinPackingFeasible BinPackingInstance)

/-- **Packing.** The bins contain exactly the given items, counted with multiplicity, and
no bin has total size greater than the capacity `C`. Empty bins are allowed. -/
@[expose] def IsPacking (items : List ℕ) (C : ℕ) (bins : List (List ℕ)) : Prop :=
  bins.flatten.Perm items ∧ ∀ b ∈ bins, b.sum ≤ C

/-- **Packing criterion.** The flattened bins must permute the items, and each bin's sum
must be at most the capacity. -/
theorem isPacking_iff {items : List ℕ} {C : ℕ} {bins : List (List ℕ)} :
    IsPacking items C bins ↔ bins.flatten.Perm items ∧ ∀ b ∈ bins, b.sum ≤ C :=
  Iff.rfl

/-- **Decision feasibility.** A decision instance is feasible exactly when its items
admit a packing at its capacity with exactly the specified number of bins. -/
theorem binPackingFeasible_iff_exists {i : BinPackingInstance} :
    BinPackingFeasible i ↔ ∃ bins, bins.length = i.2.2 ∧ IsPacking i.1 i.2.1 bins := by
  simp only [BinPackingFeasible, isPacking_iff]

private theorem exists_feasible_count {items : List ℕ} {C : ℕ} (hfit : ∀ a ∈ items, a ≤ C) :
    ∃ K, BinPackingFeasible (items, C, K) := by
  let bins := items.map (fun a => [a])
  refine ⟨items.length, binPackingFeasible_iff_exists.mpr ⟨bins, by simp [bins], ?_⟩⟩
  apply isPacking_iff.mpr
  constructor
  · have hflatten : bins.flatten = items := by
      simpa only [bins, ← List.flatMap_def] using List.flatMap_singleton' items
    rw [hflatten]
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
    simpa using hfit a ha

/-- **Optimal bin count.** If every item fits individually at capacity `C`, this is the
smallest number of bins in any packing of the items. -/
noncomputable def optBins (items : List ℕ) (C : ℕ) (hfit : ∀ a ∈ items, a ≤ C) : ℕ := by
  classical
  exact Nat.find (exists_feasible_count hfit)

/-- **Attainment of the optimum.** If every item fits individually, there is a packing
whose length is the optimal bin count. -/
theorem exists_packing_optBins {items : List ℕ} {C : ℕ} (hfit : ∀ a ∈ items, a ≤ C) :
    ∃ bins, bins.length = optBins items C hfit ∧ IsPacking items C bins := by
  classical
  exact binPackingFeasible_iff_exists.mp (Nat.find_spec (exists_feasible_count hfit))

/-- **Minimality of the optimum.** If every item fits individually, the optimum is at most
the number of bins in any packing at the same capacity. -/
theorem optBins_le {items : List ℕ} {C : ℕ} {bins : List (List ℕ)}
    (hfit : ∀ a ∈ items, a ≤ C) (h : IsPacking items C bins) :
    optBins items C hfit ≤ bins.length := by
  classical
  exact Nat.find_min' (exists_feasible_count hfit)
    (binPackingFeasible_iff_exists.mpr ⟨bins, rfl, h⟩)

/-- **Load bound.** In a packing, the total item size is at most the capacity times the
number of bins, even at capacity zero. -/
theorem sum_le_capacity_mul_length {items : List ℕ} {C : ℕ} {bins : List (List ℕ)}
    (h : IsPacking items C bins) : items.sum ≤ C * bins.length := by
  obtain ⟨hperm, hcap⟩ := isPacking_iff.mp h
  calc
    items.sum = (bins.map List.sum).sum := hperm.sum_eq.symm.trans List.sum_flatten
    _ ≤ (bins.map (fun _ => C)).sum := List.sum_le_sum hcap
    _ = C * bins.length := by rw [List.map_const', List.sum_replicate_nat, mul_comm]

/-- **Volume lower bound.** For positive capacity `C`, any packing uses at least the
ceiling of the ratio of the total item size to `C` bins. -/
theorem ceil_volume_le {items : List ℕ} {C : ℕ} {bins : List (List ℕ)}
    (h : IsPacking items C bins) (hC : 0 < C) :
    ⌈(items.sum : ℝ) / (C : ℝ)⌉₊ ≤ bins.length := by
  apply Nat.ceil_le.mpr
  apply (div_le_iff₀ (Nat.cast_pos.mpr hC : (0 : ℝ) < C)).mpr
  rw [mul_comm (bins.length : ℝ), ← Nat.cast_mul]
  exact Nat.cast_le.mpr (sum_le_capacity_mul_length h)

/-- **Jointly overfull bins.** The sum of the two bin loads strictly exceeds `C`. -/
def JointlyOverfull (C : ℕ) (b b' : List ℕ) : Prop := C < b.sum + b'.sum

/-- **Merged-bin criterion.** Two bins are jointly overfull exactly when their
concatenated contents fail the capacity constraint. -/
theorem jointlyOverfull_iff_not_fit {C : ℕ} {b b' : List ℕ} :
    JointlyOverfull C b b' ↔ ¬ (b ++ b').sum ≤ C := by
  rw [JointlyOverfull, List.sum_append, not_le]

end Cslib.Algorithms.Lean.Online.BinPacking

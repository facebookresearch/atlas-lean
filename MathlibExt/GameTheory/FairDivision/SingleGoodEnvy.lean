/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GameTheory.FairDivision.EnvyFreeBundleValue

/-!
# Exact envy-freeness for one indivisible good

If each of two agents values the sole indivisible good strictly positively, every complete
allocation leaves one agent with an empty bundle. That agent values the empty bundle at zero
and strictly prefers the other agent's bundle, so the allocation is not envy-free.

## References

Ioannis Caragiannis, David Kurokawa, Hervé Moulin, Ariel D. Procaccia, Nisarg Shah, and
Junxing Wang, *The Unreasonable Fairness of Maximum Nash Welfare*, ACM Transactions on
Economics and Computation 7(3), 2019, pp. 1–32, §1 (the single-good, two-player example),
<https://doi.org/10.1145/3355902>.
-/

public section

namespace MathlibExt.GameTheory.FairDivision.Indivisible

/-- **Exact envy-freeness can be impossible for indivisible goods.** If both agents `i : Fin 2`
assign strictly positive real value `v i ()` to the sole good `() : Unit`, then no complete
allocation `A : Unit → Fin 2` is envy-free. The agent who receives nothing values the empty
bundle at zero and the recipient's singleton bundle at `v i ()` in their own valuation.

This makes explicit the single-good, two-player example in §1 of *The Unreasonable Fairness
of Maximum Nash Welfare* (Caragiannis et al., 2019). -/
theorem not_isEF_singleGood (v : Fin 2 → Unit → ℝ) (hv : ∀ i, 0 < v i ())
    (A : Unit → Fin 2) : ¬ IsEF v A := by
  intro hEF
  obtain ⟨i, hi⟩ := exists_ne (A ())
  have hle := (isEF_iff_sum_ite_le v A).mp hEF i (A ())
  have hnonpos : v i () ≤ 0 := by
    simpa [Fintype.sum_unique, hi.symm] using hle
  exact (not_le_of_gt (hv i)) hnonpos

end MathlibExt.GameTheory.FairDivision.Indivisible

end

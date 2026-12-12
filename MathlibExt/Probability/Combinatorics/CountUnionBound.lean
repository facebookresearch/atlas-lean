/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Combinatorics.SecondMomentMethod

/-!
# A union bound for scans weighted by the expected number of events

Let `A i` be finitely many events, `N i` integer statistics and `pass i` a test on the value of
`N i`. If, for every count `n` that passes the test at `i`, the event `A i ∩ {N i ≥ n}` has
probability at most `P(A i) · a`, then the probability that some `A i` occurs with a passing
statistic is at most `expectedCount μ A · a = (∑ P(A i)) · a`.

* `measureReal_exists_le_expectedCount_mul`: this bound. It needs neither independence between
  the events nor monotonicity of the tests, and no measurability.

Reference: E. Birmelé, *Detecting local network motifs*, Electron. J. Statist. 6 (2012),
908–933, proof of Theorem 2.2, https://doi.org/10.1214/12-EJS698.
-/

@[expose] public section

open MeasureTheory Finset

namespace MathlibExt.Probability.Combinatorics.SecondMomentMethod

variable {Ω ι : Type*} [MeasurableSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- **Union bound for a scan, weighted by the expected count.** Let `A : ι → Set Ω` be a finite
family of events, `N : ι → Ω → ℕ` statistics, `pass : ι → ℕ → Prop` tests and `a ≥ 0`. If
`P(A i ∩ {n ≤ N i}) ≤ P(A i) · a` for every `i` and every `n` with `pass i n`, then
`P(∃ i, ω ∈ A i ∧ pass i (N i ω)) ≤ expectedCount μ A · a`, where
`expectedCount μ A = ∑ i, P(A i)`. The proof applies the hypothesis at the least passing count
of each `i`. Neither monotonicity of the tests nor independence between the `A i` is
needed. -/
theorem measureReal_exists_le_expectedCount_mul (A : ι → Set Ω) (N : ι → Ω → ℕ)
    (pass : ι → ℕ → Prop) {a : ℝ} (ha : 0 ≤ a)
    (ht : ∀ i n, pass i n → μ.real (A i ∩ {ω | n ≤ N i ω}) ≤ μ.real (A i) * a) :
    μ.real {ω | ∃ i, ω ∈ A i ∧ pass i (N i ω)} ≤ expectedCount μ A * a := by
  classical
  let E (i : ι) := A i ∩ {ω | pass i (N i ω)}
  have hE (i : ι) : μ.real (E i) ≤ μ.real (A i) * a := by
    by_cases h : ∃ n, pass i n
    · have hsub : E i ⊆ A i ∩ {ω | Nat.find h ≤ N i ω} :=
        fun _ hω => ⟨hω.1, Nat.find_min' h hω.2⟩
      exact (measureReal_mono hsub).trans (ht i _ (Nat.find_spec h))
    · have hempty : E i = ∅ := Set.Subset.antisymm
          (fun ω hω => (h ⟨N i ω, hω.2⟩).elim) (Set.empty_subset _)
      rw [hempty, measureReal_empty]
      exact mul_nonneg measureReal_nonneg ha
  have hu : {ω | ∃ i, ω ∈ A i ∧ pass i (N i ω)} = ⋃ i ∈ (univ : Finset ι), E i := by
    ext ω; simp [E]
  rw [hu, expectedCount, sum_mul]
  exact (measureReal_biUnion_finset_le _ _).trans (sum_le_sum fun i _ => hE i)

end MathlibExt.Probability.Combinatorics.SecondMomentMethod

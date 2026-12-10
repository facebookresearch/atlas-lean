/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-! # Comparing conditional plays under independent Thompson scores -/

@[expose] public section

namespace Cslib.MachineLearning.Bandit

open MeasureTheory Finset
open scoped ENNReal

variable {k : ℕ}

private theorem scoreBox (μ : Fin k → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)]
    (b : Fin k) (y : ℝ) (s : Set ℝ) :
    Measure.pi μ (Set.univ.pi fun j ↦ if j = b then s else Set.Iic y) =
      μ b s * ∏ j ∈ univ.erase b, μ j (Set.Iic y) := by
  classical
  rw [Measure.pi_pi, ← mul_prod_erase _ _ (mem_univ b)]
  simp only [↓reduceIte]
  congr 1
  apply prod_congr rfl
  intro j hj
  simp [(mem_erase.mp hj).1]

/-- **Threshold comparison for Thompson sampling.** Let the real scores $q_j$ of finitely many
arms be independent with laws $Q_j$. Let $W_j$ be the event that $q_j$ strictly exceeds every
other score. For distinct arms $i,b$ and a real threshold $y$, put $G=\{q_i\le y\}$ and
$p=Q_b((y,\infty))$, so that $1-p=Q_b((-\infty,y])$. Then
$p\,\Pr(W_i\cap G)\le (1-p)\,\Pr(W_b\cap G)$. The strict-winner events exclude ties. The bound
also holds for laws with atoms and for $p=0$ or $p=1$.

Source: S. Agrawal and N. Goyal, *Near-optimal Regret Bounds for Thompson Sampling*,
J. ACM 64(5), 2017, doi:10.1145/3088510; corrected author copy, pp. A:7–A:8, Lemma 2.8 and its
proof (conditional comparison with the optimal arm, stated as a ratio for Thompson draws).
The source does not state the cross-multiplied inequality for any two distinct arms, any real
threshold and arbitrary independent score laws. -/
theorem thompson_threshold_play_comparison (μ : Fin k → Measure ℝ) [∀ j, IsProbabilityMeasure (μ j)]
    {i b : Fin k} (hib : i ≠ b) (y : ℝ) :
    μ b (Set.Ioi y) * Measure.pi μ {q | (∀ j, j ≠ i → q j < q i) ∧ q i ≤ y} ≤
      μ b (Set.Iic y) * Measure.pi μ {q | (∀ j, j ≠ b → q j < q b) ∧ q i ≤ y} := by
  let M := ∏ j ∈ univ.erase b, μ j (Set.Iic y)
  have hu : Measure.pi μ {q | (∀ j, j ≠ i → q j < q i) ∧ q i ≤ y} ≤ μ b (Set.Iic y) * M := by
    rw [← scoreBox μ b y (Set.Iic y)]
    apply measure_mono
    intro q hq j _
    simp only [ite_self]
    by_cases hji : j = i
    · simpa [hji] using hq.2
    · exact (hq.1 j hji).le.trans hq.2
  have hl : μ b (Set.Ioi y) * M ≤
      Measure.pi μ {q | (∀ j, j ≠ b → q j < q b) ∧ q i ≤ y} := by
    rw [← scoreBox μ b y (Set.Ioi y)]
    apply measure_mono
    intro q hq
    have hb : y < q b := by simpa using hq b (Set.mem_univ _)
    have hj (j : Fin k) (hne : j ≠ b) : q j ≤ y := by simpa [hne] using hq j (Set.mem_univ _)
    exact ⟨fun j hne ↦ (hj j hne).trans_lt hb, hj i hib⟩
  calc
    _ ≤ μ b (Set.Ioi y) * (μ b (Set.Iic y) * M) := mul_le_mul_of_nonneg_left hu zero_le
    _ = μ b (Set.Iic y) * (μ b (Set.Ioi y) * M) := mul_left_comm ..
    _ ≤ _ := mul_le_mul_of_nonneg_left hl zero_le

end Cslib.MachineLearning.Bandit

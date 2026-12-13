/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic

/-! # Correlated recommendations under distributional contamination -/

@[expose] public noncomputable section
namespace MathlibExt.GameTheory.ObedienceContamination

open Finset

/-- **Obedience against a switched recommendation.** A finite outcome space records both
players' recommended moves. For each allowed deviation $j$, $g_j(s)$ is the payoff for
obeying minus the payoff for switching in outcome $s$, set to zero when the triggering
recommendation was not made. A joint law is obedient when every expected difference is
nonnegative. This unnormalized formulation also handles recommendations of probability zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 7.2.3 and Remark 7.2.4, pp. 143–144,
give the conditional and weighted obedience tests. This payoff table is defined here. -/
def Obeys {I D : Type*} [Fintype I] (g : D → I → ℝ) (p : I → ℝ) :=
  ∀ j, 0 ≤ ∑ i, p i * g j i

/-- **Sharp worst slack under contamination.** Mix a fixed recommendation law with any other
law on a nonempty finite outcome space, using contamination fraction $0≤t≤1$. For a given
deviation its least achievable expected obedience slack is $(1-t)S+t m$, where $S$ is the
original expected slack and $m$ the smallest outcome slack. A point mass realizes the worst
case, even for a previously unused recommendation. The original weights may be any reals
for this affine identity; a probability law is its intended application.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, pp. 143–144, gives the unnormalized
linear constraints. The exact contamination minimum and extremizer are proved here. -/
theorem worst {I : Type*} [Fintype I] (p g : I → ℝ) (t : ℝ) (ht : 0 ≤ t)
    (i₀ : I) (low : ∀ i, g i₀ ≤ g i) :
    let S := ∑ i, p i * g i
    IsLeast {v : ℝ | ∃ q : I → ℝ, (∀ i, 0 ≤ q i) ∧ (∑ i, q i) = 1 ∧
      v = ∑ i, ((1 - t) * p i + t * q i) * g i} ((1 - t) * S + t * g i₀) := by
  classical
  intro S
  have eq (q : I → ℝ) : (∑ i, ((1 - t) * p i + t * q i) * g i) =
      (1 - t) * S + t*∑ i, q i * g i := by
    dsimp [S]; rw [mul_sum, mul_sum,← sum_add_distrib]; apply sum_congr rfl; intro i _; ring
  constructor
  · refine ⟨fun i => if i=i₀ then 1 else 0, fun i => by dsimp; split_ifs <;> norm_num, by simp, ?_⟩
    rw [eq]; simp [ite_mul]
  · rintro _ ⟨q, nn, total, rfl⟩; rw [eq]; apply add_le_add_right
    apply mul_le_mul_of_nonneg_left _ ht
    have bound := sum_le_sum (s := univ) (fun i _ => mul_le_mul_of_nonneg_left (low i) (nn i))
    simpa [← sum_mul, total] using bound

/-- **All tolerable contamination levels.** Suppose a baseline recommendation distribution on
finitely many outcomes is obedient. For each deviation $j$ let $S_j$ be its nonnegative baseline
slack and $m_j$ its worst outcome slack. A fraction $t∈[0,1]$ is safe against every contaminating
law exactly when $t≤S_j/(S_j-m_j)$ for each $j$ with $m_j<0$. Nonnegative minima impose no
restriction. In particular a binding baseline constraint with a negative outcome allows no positive
contamination. The extremizing outcome need not be the same for different deviations.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Remark 7.2.4, pp. 143–144, states obedience at one
fixed distribution. The universal range and the sharp cutoffs for mixtures are proved here. -/
theorem safe_iff {I D : Type*} [Fintype I] (p : I → ℝ) (g : D → I → ℝ) (base : Obeys g p)
    (i₀ : D → I) (low : ∀ j i, g j (i₀ j) ≤ g j i) (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    let S := fun j => ∑ i, p i * g j i; let m := fun j => g j (i₀ j)
    (∀ q : I → ℝ, (∀ i, 0 ≤ q i) → (∑ i, q i) = 1 → Obeys g (fun i => (1 - t) * p i + t * q i)) ↔
      ∀ j, m j < 0 → t ≤ S j / (S j - m j) := by
  intro S m; constructor
  · intro safe j neg
    have den : 0 < S j - m j := by linarith [base j]
    apply (le_div_iff₀ den).2
    obtain ⟨q, nn, sum, eq⟩ := (worst p (g j) t ht.1 (i₀ j) (low j)).1
    have h := safe q nn sum j
    change (1 - t) * S j + t * m j = _ at eq; linarith
  · intro bounds q nn sum j
    have le := (worst p (g j) t ht.1 (i₀ j) (low j)).2 ⟨q, nn, sum, rfl⟩
    change (1 - t) * S j + t * m j ≤ _ at le
    by_cases neg : m j < 0
    · have den : 0 < S j - m j := by linarith [base j]
      linarith [(le_div_iff₀ den).1 (bounds j neg)]
    · exact (add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (base j))
        (mul_nonneg ht.1 (le_of_not_gt neg))).trans le

end MathlibExt.GameTheory.ObedienceContamination

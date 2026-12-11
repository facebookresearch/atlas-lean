/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.UCBStar
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Counting pulls under the horizon-dependent UCB$^\ast$ rule

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/

@[expose] public section

open Finset Real MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

variable {ν : StochasticBandit 2}

/-- **Expected pulls of a horizon-index arm.** Fix a two-arm bandit, a horizon $T$, arms $a,i$,
a positive count $u$, and thresholds $b,\theta$. Let $M_{j,s}$ be the average of the first $s$
stack rewards of arm $j$, and $B_s=\sqrt{2\log(T/s)/s}$. If $B_s\le b-\theta$ for $u\le s\le T$,
the expected pull count of arm $i$ when the $\mathrm{UCB}^{\ast}$ policy with horizon $T$ is run
for $T$ rounds, under the canonical law of that policy and bandit, obeys

$$\mathbb E N_i(T)\le u+\sum_{s=1}^T\bigl[\Pr(M_{i,s}\ge\theta)+T\Pr(M_{a,s}+B_s\le b)\bigr].$$

The probabilities on the right are under the independent reward-stack law.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §4 (begins on p. 6;
states the UCB$^\ast$ index in Algorithm 5 and gives Theorem 8, both on p. 7); the source
does not state this inequality.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem integral_pullCount_star_le (T : ℕ) (a i : Fin 2) {u : ℕ} (hu : 0 < u) (b θ : ℝ)
    (hsmall : ∀ s ∈ Icc u T, √(2 * log ((T : ℝ) / s) / s) ≤ b - θ) :
    ∫ h, (pullCount i h : ℝ) ∂canonicalLaw ν (ucbStar T) T ≤ u +
      ∑ s ∈ Icc 1 T, ((UCB.stackLaw ν).real {X | θ ≤ UCB.empMean (fun r ↦ X r i) s} +
        (T : ℝ) * (UCB.stackLaw ν).real {X | UCB.empMean (fun r ↦ X r a) s +
          √(2 * log ((T : ℝ) / s) / s) ≤ b}) := by
  classical
  let P := UCB.stackLaw ν
  let S := Icc 1 T
  let A (s : ℕ) : Set (ℕ → Fin 2 → ℝ) := {X | UCB.empMean (fun r ↦ X r a) s +
      √(2 * log ((T : ℝ) / s) / s) ≤ b}
  let B (s : ℕ) : Set (ℕ → Fin 2 → ℝ) := {X | θ ≤ UCB.empMean (fun r ↦ X r i) s}
  let E := ⋃ s ∈ S, A s
  have mA (s) : MeasurableSet (A s) :=
    measurableSet_le ((UCB.measurable_empMean_entry a s).add_const _) measurable_const
  have mB (s) : MeasurableSet (B s) :=
    measurableSet_le measurable_const (UCB.measurable_empMean_entry i s)
  have mE : MeasurableSet E := MeasurableSet.biUnion S.countable_toSet fun s _ ↦ mA s
  let oneB := fun s ↦ (B s).indicator (1 : (ℕ → Fin 2 → ℝ) → ℝ)
  let oneE := E.indicator (1 : (ℕ → Fin 2 → ℝ) → ℝ)
  have iB (s) : Integrable (oneB s) P := (integrable_const _).indicator (mB s)
  have iE : Integrable oneE P := (integrable_const _).indicator mE
  let F := fun X ↦ (u : ℝ) + (∑ s ∈ S, oneB s X) + (T : ℝ) * oneE X
  have iSum : Integrable (fun X ↦ ∑ s ∈ S, oneB s X) P := integrable_finsetSum _ fun s _ ↦ iB s
  have iF : Integrable F P := ((integrable_const _).add iSum).add (iE.const_mul _)
  have hpath (X) : (pullCount i (starRun T X T) : ℝ) ≤ F X := by
    have eSum : (∑ s ∈ S, oneB s X) = ((S.filter (fun s ↦ X ∈ B s)).card : ℝ) := by
      simp [oneB, Set.indicator_apply]
    by_cases he : X ∈ E
    · have hc := pullCount_le i (starRun T X T)
      have hc' : (pullCount i (starRun T X T) : ℝ) ≤ T := by exact_mod_cast hc
      simp only [F, eSum, oneE, Set.indicator_of_mem he, Pi.one_apply, mul_one]
      linarith [Nat.cast_nonneg u (α := ℝ),
        Nat.cast_nonneg (S.filter (fun s ↦ X ∈ B s)).card (α := ℝ)]
    · have hg (s) (hs : s ∈ S) : b < UCB.empMean (fun r ↦ X r a) s +
          √(2 * log ((T : ℝ) / s) / s) := lt_of_not_ge (fun hn ↦
        he (Set.mem_iUnion₂.mpr ⟨s, hs, (show X ∈ A s from hn)⟩))
      have hc := pullCount_starRun_le_of_good T X a i hu b θ hg hsmall
      simp only [F, eSum, oneE, Set.indicator_of_notMem he, mul_zero, add_zero]
      exact_mod_cast hc
  have hN : Integrable (fun X ↦ (pullCount i (starRun T X T) : ℝ)) P :=
    (integrable_const (T : ℝ)).mono'
      (((measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
        (measurable_detRun (fun t ↦ measurable_ucbStarArm T t) T))).aestronglyMeasurable)
      (ae_of_all _ fun X ↦ by simpa using pullCount_le i (starRun T X T))
  rw [integral_canonicalLaw_eq_integral_detRun ν (ucbStar T) (fun t ↦ measurable_ucbStarArm T t)
    (fun _ ↦ rfl) T (g := fun h ↦ (pullCount i h : ℝ))
    ((measurable_of_countable Nat.cast).comp (measurable_pullCount i))]
  refine (integral_mono hN iF hpath).trans ?_
  rw [show (∫ X, F X ∂P) = u + (∑ s ∈ S, P.real (B s)) + (T : ℝ) * P.real E by
    dsimp only [F]
    have il : Integrable (fun X ↦ (u : ℝ) + ∑ s ∈ S, oneB s X) P :=
      (integrable_const _).add iSum
    have ir : Integrable (fun X ↦ (T : ℝ) * oneE X) P := iE.const_mul _
    rw [integral_add il ir, integral_add (integrable_const (u : ℝ)) iSum,
      integral_finsetSum S (fun s _ ↦ iB s), integral_const, probReal_univ, one_smul,
      integral_const_mul]
    simp only [oneE, oneB, integral_indicator_one mE, integral_indicator_one (mB _)]]
  change _ ≤ u + ∑ s ∈ S, (P.real (B s) + T * P.real (A s))
  rw [sum_add_distrib, ← mul_sum]
  linarith [mul_le_mul_of_nonneg_left (measureReal_biUnion_finset_le (μ := P) S A)
    (Nat.cast_nonneg T : (0 : ℝ) ≤ T)]

/-- **Regret as the inferior arm pull count.** In a two-arm bandit with finite arm means and
$\mu_i<\mu_a$, for any policy and horizon $T$ the expected regret equals
$(\mu_a-\mu_i)\mathbb E N_i(T)$. The expectation uses the canonical law of the policy and bandit.

Source: A. Garivier, T. Lattimore and E. Kaufmann, *On Explore-Then-Commit Strategies*,
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §2, discussion on p. 3
before equation (2).
The paper states this identity for explore-then-commit strategies with Gaussian rewards; the
statement for any policy and any arm laws with finite means is proved here.
<https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf>
-/
theorem regret_two_eq (ν : StochasticBandit 2) (policy : Policy 2) (T : ℕ) (a i : Fin 2)
    (h : ν.mean i < ν.mean a) (hν : ν.HasFiniteMeans) :
    regret ν policy T = (ν.mean a - ν.mean i) *
      ∫ H, (pullCount i H : ℝ) ∂canonicalLaw ν policy T := by
  have hai : a ≠ i := by rintro rfl; exact h.false
  have split (j : Fin 2) : j = a ∨ j = i := by
    fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all
  have hm : ν.maxMean = ν.mean a := (sup'_le _ _ (fun j _ ↦ by
    rcases split j with rfl | rfl <;> first | exact le_rfl | exact h.le)).antisymm
      (ν.mean_le_maxMean a)
  rw [regret_eq_sum_sub_mul_integral_pullCount ν policy hν T, hm, sum_eq_single i]
  · intro j _ hji
    rw [(split j).resolve_right hji, sub_self, zero_mul]
  · simp


end Cslib.MachineLearning.Bandit.GaussianCommitComparison

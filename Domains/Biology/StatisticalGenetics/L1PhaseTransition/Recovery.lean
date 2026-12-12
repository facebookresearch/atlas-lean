/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.Statistics.BasisPursuit
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Pointwise versus uniform recovery in basis pursuit -/

open Filter Matrix Set
open scoped Topology

@[expose] public section

namespace Domains.Biology.StatisticalGenetics.L1PhaseTransition

/-- The support counts nonzero coefficients, regardless of sign or magnitude.

Source: Vattikuti et al., [PMC4078394, Eq. (1) and the definition of sparsity](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
noncomputable def support {p : ℕ} (x : Fin p → ℝ) : Finset (Fin p) := by
  classical
  exact Finset.univ.filter fun j => x j ≠ 0

/-- Exact noiseless recovery means that the fixed signal is the unique minimizer of
basis pursuit. Another feasible vector with equal norm already violates recovery.

Source: Vattikuti et al., [PMC4078394, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/). -/
def Recovers {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) : Prop :=
  ∀ z, A *ᵥ z = A *ᵥ x → (∑ j, |z j|) ≤ (∑ j, |x j|) → z = x

/-- The existing restricted nullspace criterion is uniform over vectors supported on `S`.
It is not an equivalence for a single fixed vector with a prescribed sign pattern.

Source: Wainwright, *High-Dimensional Statistics* (2019), §7.2.2; Hastie, Tibshirani and Wainwright,
*Statistical Learning with Sparsity* (2015), Exercise 10.4.

This specializes the existing basis-pursuit equivalence to finite marker coordinates. -/
theorem uniform_recovery_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (S : Finset (Fin p)) :
    (∀ x, (∀ j ∉ S, x j = 0) → Recovers A x) ↔
      MathlibExt.Probability.Statistics.BasisPursuit.RestrictedNullspace A S :=
  MathlibExt.Probability.Statistics.BasisPursuit.basisPursuit_unique_iff_restrictedNullspace A S

/-- Real sign, with zero assigned sign zero rather than a choice of subgradient.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Appendix D.2](https://arxiv.org/abs/1303.6672v2). -/
noncomputable def signOf (x : ℝ) : ℝ := if 0 < x then 1 else if x < 0 then -1 else 0

/-- Right directional slope of absolute value at `x` in direction `h`. At a zero
coordinate it is `|h|`, not `signOf 0 * h`.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Fact 2.8 and Appendix D.2](https://arxiv.org/abs/1303.6672v2).

This is derived by the two signs of a nonzero coordinate and the cusp at zero. -/
noncomputable def absSlope (x h : ℝ) : ℝ := if x = 0 then |h| else signOf x * h

/-- For a sufficiently small positive step, the right directional formula for
absolute value is exact. Nonzero coordinates keep their signs locally.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Fact 2.8 and Appendix D.2](https://arxiv.org/abs/1303.6672v2).

The exact affine formula is derived on each one-sided neighborhood. -/
theorem absSlope_eventually (x h : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |x + t * h| - |x| = t * absSlope x h := by
  have hc : ContinuousAt (fun t : ℝ => x + t * h) 0 := by fun_prop
  rcases lt_trichotomy x 0 with hneg | hzero | hpos
  · have he : ∀ᶠ t in 𝓝 (0 : ℝ), x + t * h < 0 :=
      hc.eventually_lt continuousAt_const (by simpa using hneg)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with t ht
    simp [abs_of_neg ht, abs_of_neg hneg, absSlope, signOf, hneg.ne, hneg, not_lt_of_gt hneg]
  · subst x
    filter_upwards [eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))] with t ht
    simp [absSlope, abs_mul, abs_of_pos (show 0 < t from ht)]
  · have he : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < x + t * h :=
      continuousAt_const.eventually_lt hc (by simpa using hpos)
    filter_upwards [eventually_nhdsWithin_of_eventually_nhds he] with t ht
    simp [abs_of_pos ht, abs_of_pos hpos, absSlope, signOf, hpos.ne', hpos]

/-- The absolute-value increment dominates its right slope at step one, including
when the step crosses zero.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Appendix D.2](https://arxiv.org/abs/1303.6672v2).

Use either signed supporting line, or exact equality at zero. -/
theorem absSlope_le_increment (x h : ℝ) : absSlope x h ≤ |x + h| - |x| := by
  rcases lt_trichotomy x 0 with hn | rfl | hp
  · simp [absSlope, signOf, hn.ne, hn, not_lt_of_gt hn, abs_of_neg hn]
    linarith [neg_abs_le (x + h)]
  · simp [absSlope]
  · simp [absSlope, signOf, hp.ne', hp, abs_of_pos hp]
    linarith [le_abs_self (x + h)]

/-- Right slope of the `ℓ₁` norm in a direction, summed over coordinates.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Fact 2.8 and Appendix D.2](https://arxiv.org/abs/1303.6672v2). -/
noncomputable def l1Slope {p : ℕ} (x h : Fin p → ℝ) : ℝ := ∑ j, absSlope (x j) (h j)

/-- The `ℓ₁` slope is an exact finite increment for a sufficiently small positive step.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Fact 2.8 and Appendix D.2](https://arxiv.org/abs/1303.6672v2).

Intersect the finitely many neighborhoods on which the coordinate signs are stable. -/
theorem l1Slope_eventually {p : ℕ} (x h : Fin p → ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), (∑ j, |x j + t * h j|) - (∑ j, |x j|) = t * l1Slope x h := by
  have he := Filter.eventually_all.mpr (fun j : Fin p => absSlope_eventually (x j) (h j))
  filter_upwards [he] with t ht
  rw [← Finset.sum_sub_distrib, l1Slope, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun j _ => ht j)

/-- A fixed signal is recovered exactly iff the right `ℓ₁` slope is positive in every
nonzero null direction. Equality at a nonzero direction creates a tied minimizer or
an improving direction and so cannot certify unique recovery.

Source: Amelunxen, Lotz, McCoy and Tropp, [arXiv:1303.6672v2, Fact 2.8 and Appendix D.2](https://arxiv.org/abs/1303.6672v2).

This signed nullspace test is derived from the local affine formula and the global supporting
bound. -/
theorem recovers_iff_slope_pos {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ) :
    Recovers A x ↔ ∀ h, A *ᵥ h = 0 → h ≠ 0 → 0 < l1Slope x h := by
  constructor
  · intro hr h hh hn
    by_contra! hSlope
    obtain ⟨t, ht, he⟩ := (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      (l1Slope_eventually x h) |>.exists
    have ht' : 0 < t := ht
    let z := x + t • h
    have hf : A *ᵥ z = A *ᵥ x := by
      simp [z, Matrix.mulVec_add, Matrix.mulVec_smul, hh]
    have hl : (∑ j, |z j|) ≤ ∑ j, |x j| := by
      change (∑ j, |x j + t * h j|) ≤ ∑ j, |x j|
      exact sub_nonpos.mp (he.trans_le (mul_nonpos_of_nonneg_of_nonpos ht'.le hSlope))
    have hz := hr z hf hl
    apply hn
    funext j
    have hj : x j + t * h j = x j := congrFun hz j
    have hprod : t * h j = 0 := by linarith
    exact (mul_eq_zero.mp hprod).resolve_left ht'.ne'
  · intro hr z hz hl
    by_contra! hne
    let h := z - x
    have hh : A *ᵥ h = 0 := by simp [h, Matrix.mulVec_sub, hz]
    have h0 : h ≠ 0 := sub_ne_zero.mpr hne
    have hp := hr h hh h0
    have hle : l1Slope x h ≤ (∑ j, |z j|) - (∑ j, |x j|) := by
      rw [l1Slope, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun j _ => by
        have hsum : x j + h j = z j := by simp [h]
        simpa [hsum] using absSlope_le_increment (x j) (h j)
    linarith

/-- The zero signal is always the unique basis-pursuit minimizer at zero data, even
for a rank-deficient design. The relative prediction error is not needed at this signal.

Source: Vattikuti et al., [PMC4078394, Proposition 1 and the normalized error definition](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/).

A sum of absolute values is zero only when every coordinate is zero. -/
theorem recovers_zero {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) : Recovers A 0 := by
  intro z _ hz
  have h0 : (∑ j, |z j|) ≤ 0 := by simpa using hz
  funext j
  have hle : |z j| ≤ ∑ k, |z k| :=
    Finset.single_le_sum (f := fun k => |z k|) (fun _ _ => abs_nonneg _) (Finset.mem_univ j)
  exact abs_eq_zero.mp (le_antisymm (hle.trans h0) (abs_nonneg _))

/-- Multiplying both the design and response by the same nonzero scalar does not
change noiseless recovery. Positive Gaussian entry variance thus only fixes scale.

Source: Vattikuti et al., [PMC4078394, Proposition 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC4078394/).

The constraint sets coincide after cancellation of the common scalar. -/
theorem recovers_smul_iff {n p : ℕ} (A : Matrix (Fin n) (Fin p) ℝ) (x : Fin p → ℝ)
    {c : ℝ} (hc : c ≠ 0) : Recovers (c • A) x ↔ Recovers A x := by
  have he (z : Fin p → ℝ) : (c • A) *ᵥ z = (c • A) *ᵥ x ↔ A *ᵥ z = A *ᵥ x := by
    rw [Matrix.smul_mulVec, Matrix.smul_mulVec]
    constructor
    · intro h
      funext i
      exact (mul_left_cancel₀ hc (congrFun h i))
    · intro h
      rw [h]
  simp only [Recovers, he]

end Domains.Biology.StatisticalGenetics.L1PhaseTransition

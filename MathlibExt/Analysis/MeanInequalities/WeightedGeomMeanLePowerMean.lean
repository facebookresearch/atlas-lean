/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.MeanInequalities

/-!
# The weighted geometric mean is at most the weighted power mean

For positive weights summing to one, positive numbers `u i` and `r > 0`,
`∏ u i ^ θ i ≤ (∑ θ i u i ^ r) ^ (1 / r)`: the weighted inequality of arithmetic and geometric
means (`Real.geom_mean_le_arith_mean_weighted`) applied to the numbers `u i ^ r` gives the
inequality raised to the power `r`.

Source: G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
Press, 1952, Chapter II, Theorem 16.
-/

namespace MetaMathlibExt

open Real

@[expose] public section

/-- **The weighted geometric mean is at most the weighted power mean.** Let
$\theta_1, \dots, \theta_n > 0$ with $\sum_i \theta_i = 1$, let $u_1, \dots, u_n > 0$ and $r > 0$.
Then $u_1^{\theta_1} \cdots u_n^{\theta_n} \le (\theta_1 u_1^r + \dots + \theta_n u_n^r)^{1/r}$.

Source: G. H. Hardy, J. E. Littlewood and G. Pólya, *Inequalities*, 2nd ed., Cambridge University
Press, 1952, Chapter II, Theorem 16. -/
public theorem prod_rpow_le_sum_mul_rpow_rpow_inv {n : ℕ} (θ u : Fin n → ℝ)
    (hθ : ∀ i, 0 < θ i) (hsum : ∑ i, θ i = 1) (hu : ∀ i, 0 < u i) {r : ℝ} (hr : 0 < r) :
    ∏ i, u i ^ θ i ≤ (∑ i, θ i * u i ^ r) ^ (1 / r) := by
  have h1 := Real.geom_mean_le_arith_mean_weighted Finset.univ θ (fun i => u i ^ r)
    (fun i _ => (hθ i).le) hsum (fun i _ => (rpow_pos_of_pos (hu i) r).le)
  have h2 : ∏ i, (u i ^ r) ^ θ i = (∏ i, u i ^ θ i) ^ r := by
    rw [← Real.finsetProd_rpow _ _ (fun i _ => (rpow_pos_of_pos (hu i) _).le)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [← rpow_mul (hu i).le, ← rpow_mul (hu i).le, mul_comm]
  rw [h2] at h1
  have hP : 0 ≤ ∏ i, u i ^ θ i :=
    Finset.prod_nonneg fun i _ => (rpow_pos_of_pos (hu i) _).le
  calc ∏ i, u i ^ θ i = ((∏ i, u i ^ θ i) ^ r) ^ (1 / r) := by
        rw [one_div, rpow_rpow_inv hP hr.ne']
    _ ≤ (∑ i, θ i * u i ^ r) ^ (1 / r) :=
        rpow_le_rpow (rpow_nonneg hP r) h1 (one_div_pos.mpr hr).le

end

end MetaMathlibExt

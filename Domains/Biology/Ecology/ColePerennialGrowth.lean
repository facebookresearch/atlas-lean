/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.Algebra.InfiniteSum.Defs
public import Mathlib.Topology.Algebra.Ring.Real
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Growth factor of the immortal perennial

In Cole's model, an immortal perennial starts breeding at age one and produces `b > 0`
offspring in each year. For a positive growth factor `λ`, its discrete Euler–Lotka series
`∑_{x ≥ 1} b λ^{-x}` converges to one exactly when `λ = b + 1`. This expresses Cole's
intrinsic rate `r = ln (b + 1)` in terms of the growth factor `λ = exp r` and makes
convergence part of the equation.

## References

* LaMont C. Cole, *The Population Consequences of Life History Phenomena*,
  The Quarterly Review of Biology 29(2) (1954), 103–137, p. 117, eq. (21),
  and p. 118, eq. (23). https://doi.org/10.1086/400074
-/

public section

namespace WantedExt.Biology.Ecology.ColeParadoxWanted

/-- **Growth factor of the immortal perennial** (Cole 1954, eq. (23)). For `b > 0` offspring
per year and `λ > 0`, the discrete Euler–Lotka equation `∑_{x ≥ 1} b λ^{-x} = 1` holds (as a
convergent series) if and only if `λ = b + 1`.

Source: Cole (1954), p. 118, eq. (23). -/
theorem perennial_hasSum_iff {b lam : ℝ} (hb : 0 < b) (hlam : 0 < lam) :
    HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) 1 ↔ lam = b + 1 := by
  simp only [pow_succ', ← mul_assoc]
  have hpos : 0 < lam⁻¹ := inv_pos.mpr hlam
  have hgeom (hq : lam⁻¹ < 1) : HasSum (fun x : ℕ ↦ (b * lam⁻¹) * lam⁻¹ ^ x)
      (b * lam⁻¹ / (1 - lam⁻¹)) := by
    rw [div_eq_mul_inv]
    exact (hasSum_geometric_of_lt_one hpos.le hq).mul_left _
  have hvalue (hq : lam⁻¹ < 1) : b * lam⁻¹ / (1 - lam⁻¹) = 1 ↔ lam = b + 1 := by
    have hadd : b * lam⁻¹ + lam⁻¹ = (b + 1) / lam := by
      rw [div_eq_mul_inv, add_mul, one_mul]
    rw [div_eq_one_iff_eq (sub_pos.mpr hq).ne', eq_sub_iff_add_eq, hadd,
      div_eq_one_iff_eq hlam.ne']
    exact eq_comm
  constructor
  · intro h
    have hs := (summable_mul_left_iff (mul_ne_zero hb.ne' hpos.ne')).mp h.summable
    have hq : lam⁻¹ < 1 := by
      simpa only [Real.norm_eq_abs, abs_of_pos hpos] using
        summable_geometric_iff_norm_lt_one.mp hs
    exact (hvalue hq).mp ((hgeom hq).unique h)
  · intro h
    have hq : lam⁻¹ < 1 := by
      rw [h]
      exact inv_lt_one_of_one_lt₀ (lt_add_of_pos_left _ hb)
    simpa only [(hvalue hq).mpr h] using hgeom hq

end WantedExt.Biology.Ecology.ColeParadoxWanted

/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Cole's paradox

In Cole's model of discrete annual breeding with maturity at age one, let an annual have
positive growth factor `B`. Let an immortal perennial produce `b > 0` offspring per year,
with a positive growth factor `λ` satisfying the convergent Euler–Lotka series
`∑_{x ≥ 1} b λ^{-x} = 1`. The intrinsic rates `ln B` and `ln λ` agree exactly when `B = b + 1`.

## References

* LaMont C. Cole, *The Population Consequences of Life History Phenomena*,
  The Quarterly Review of Biology 29(2) (1954), 103–137, pp. 117–118, eqs. (21) and (23).
  https://doi.org/10.1086/400074
-/

public section

namespace WantedExt.Biology.Ecology.ColeParadoxWanted

/-- **Cole's paradox** (Cole 1954, pp. 117–118). Let the annual have growth factor `B > 0` and
the immortal perennial with `b > 0` offspring per year have growth factor `λ > 0` solving
`∑_{x ≥ 1} b λ^{-x} = 1`. Then the two intrinsic rates agree, `ln B = ln λ`, if and only if
`B = b + 1`.

Source: Cole (1954), pp. 117–118, eqs. (21), (23). -/
theorem log_annual_eq_log_perennial_iff {B b lam : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hlam : 0 < lam) (hper : HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) 1) :
    Real.log B = Real.log lam ↔ B = b + 1 := by
  let q := lam⁻¹
  have hq : 0 < q := inv_pos.mpr hlam
  have hper' : HasSum (fun x : ℕ ↦ (b * q) * q ^ x) 1 := by
    simpa only [q, pow_succ', mul_assoc] using hper
  have hgeomSummable : Summable (fun x : ℕ ↦ q ^ x) :=
    (summable_mul_left_iff (mul_ne_zero hb.ne' hq.ne')).mp hper'.summable
  have hq_lt : q < 1 := by
    simpa only [Real.norm_eq_abs, abs_of_pos hq] using
      summable_geometric_iff_norm_lt_one.mp hgeomSummable
  have hsum : b * q / (1 - q) = 1 := by
    rw [div_eq_mul_inv]
    exact ((hasSum_geometric_of_lt_one hq.le hq_lt).mul_left (b * q)).unique hper'
  have hbq : b * q = 1 - q := by
    simpa only [one_mul] using (div_eq_iff (sub_ne_zero.mpr hq_lt.ne')).mp hsum
  have hlam_eq : lam = b + 1 := by
    have hdiv : (b + 1) / lam = 1 := by
      rw [div_eq_mul_inv]
      change (b + 1) * q = 1
      rw [add_mul, one_mul, hbq, sub_add_cancel]
    simpa only [one_mul] using ((div_eq_iff hlam.ne').mp hdiv).symm
  rw [← hlam_eq]
  exact Real.log_injOn_pos.eq_iff hB hlam

end WantedExt.Biology.Ecology.ColeParadoxWanted

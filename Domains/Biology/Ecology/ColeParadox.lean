/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Defs
import Domains.Biology.Ecology.ColePerennialGrowth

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

namespace Domains.Biology.Ecology.ColeParadox

/-- **Cole's paradox** (Cole 1954, pp. 117–118). Let the annual have growth factor `B > 0` and
the immortal perennial with `b > 0` offspring per year have growth factor `λ > 0` solving
`∑_{x ≥ 1} b λ^{-x} = 1`. Then the two intrinsic rates agree, `ln B = ln λ`, if and only if
`B = b + 1`.

Source: Cole (1954), pp. 117–118, eqs. (21), (23). -/
theorem log_annual_eq_log_perennial_iff {B b lam : ℝ} (hB : 0 < B) (hb : 0 < b)
    (hlam : 0 < lam) (hper : HasSum (fun x : ℕ => b * lam⁻¹ ^ (x + 1)) 1) :
    Real.log B = Real.log lam ↔ B = b + 1 := by
  have hlam_eq := (ColePerennialGrowth.perennial_hasSum_iff hb hlam).mp hper
  rw [← hlam_eq]
  exact Real.log_injOn_pos.eq_iff hB hlam

end Domains.Biology.Ecology.ColeParadox

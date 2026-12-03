/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The chromatographic retention factor

In an elution chromatogram, let `t_M > 0` be the hold-up time, the retention time of an unretained
component, and `t_R ≥ t_M` the retention time of a sample component (volumes may replace times).
The retention factor of the component is its adjusted retention time `t_R - t_M` in units of the
hold-up time, `k = (t_R - t_M) / t_M ≥ 0`, so that `t_R = t_M (1 + k)`. When the component's
distribution constant does not depend on its concentration, `k` is also the equilibrium ratio of
its amounts in the stationary and mobile phases, and the retardation factor `R`, the fraction of
the component in the mobile phase, satisfies `k = (1 - R) / R` and `R = 1 / (1 + k) = t_M / t_R`.
That assumption is physical; here it is the hypothesis that the ratio of the amounts is `k`.

## Main definitions and results

* `retentionFactor`: the retention factor `k = (t_R - t_M) / t_M`.
* `retentionFactor_spec`: `k ≥ 0` and `t_R = t_M (1 + k)`, and, when the amounts in the two phases
  are in the ratio `k`, the relations between `k` and the retardation factor `R`, with
  `log₁₀ k = log₁₀ ((1 - R) / R)` for a retained component.

## References

* L. S. Ettre, "Nomenclature for chromatography (IUPAC Recommendations 1993)",
  *Pure and Applied Chemistry* 65(4) (1993), 819–872, Sections 3.7.12, 3.7.12.1 and 3.7.13.
  https://doi.org/10.1351/pac199365040819
-/

namespace Domains.Biology.Biochemistry.ChromatographicRetention

/-- **Retention factor** (IUPAC 1993, Section 3.7.12). For an elution chromatogram with hold-up
time `tM > 0`, the retention time of an unretained component, and retention time `tR ≥ tM` of a
sample component, the retention factor of the component is its adjusted retention time
`tR - tM` in units of the hold-up time:

`k = (tR - tM) / tM`.

Volumes may replace times. Equivalently `tR = tM (1 + k)`, and when the component's distribution
constant does not depend on its concentration, `k` is the equilibrium ratio of its amounts in the
stationary and mobile phases, and the retardation factor `R`, the fraction of the component in
the mobile phase, satisfies `k = (1 - R) / R` and `R = 1 / (1 + k) = tM / tR`, with `0 < R ≤ 1`.
`retentionFactor_spec` proves these relations, taking the ratio of the amounts as a hypothesis.
At `tM = 0`, Lean's convention `x / 0 = 0` gives `0`. -/
@[expose] public noncomputable def retentionFactor (tM tR : ℝ) : ℝ := (tR - tM) / tM

/-- **Retention factor and retardation factor** (IUPAC 1993, Sections 3.7.12, 3.7.12.1 and
3.7.13). Let `tM > 0` be the hold-up time, `tR ≥ tM` the retention time of a sample component,
and `k = (tR - tM) / tM` its retention factor (`retentionFactor`). Then:

1. `k ≥ 0` and `tR = tM (1 + k)`, and `k > 0` if and only if `tR > tM`;
2. if the component's amounts `nS` in the stationary phase and `nM > 0` in the mobile phase are
   in the ratio `nS / nM = k`, as at equilibrium when its distribution constant does not depend
   on its concentration, then the retardation factor `R = nM / (nS + nM)`, the fraction of the
   component in the mobile phase, satisfies `k = (1 - R) / R`, `R = 1 / (1 + k)`,
   `R = tM / tR` and `0 < R ≤ 1`;
3. for such amounts, `k > 0` if and only if `R < 1`, and then `(1 - R) / R > 0` and
   `log₁₀ k = log₁₀ ((1 - R) / R)`, the `R_M` value of planar chromatography, where `log₁₀` is
   `Real.logb 10`. -/
public theorem retentionFactor_spec {tM tR : ℝ} (htM : 0 < tM) (htR : tM ≤ tR) :
    0 ≤ retentionFactor tM tR ∧ tR = tM * (1 + retentionFactor tM tR) ∧
      (0 < retentionFactor tM tR ↔ tM < tR) ∧
      ∀ nS nM R : ℝ, 0 < nM → nS / nM = retentionFactor tM tR → R = nM / (nS + nM) →
        retentionFactor tM tR = (1 - R) / R ∧ R = 1 / (1 + retentionFactor tM tR) ∧
          R = tM / tR ∧ 0 < R ∧ R ≤ 1 ∧ (0 < retentionFactor tM tR ↔ R < 1) ∧
          (0 < retentionFactor tM tR → 0 < (1 - R) / R ∧
            Real.logb 10 (retentionFactor tM tR) = Real.logb 10 ((1 - R) / R)) := by
  set k := retentionFactor tM tR with hk
  have hk₀ : 0 ≤ k := div_nonneg (sub_nonneg.2 htR) htM.le
  have htRk : tR = tM * (1 + k) := by
    rw [hk, retentionFactor]
    field_simp
    ring
  refine ⟨hk₀, htRk, ?_, fun nS nM R hnM hratio hR ↦ ?_⟩
  · rw [hk, retentionFactor, div_pos_iff_of_pos_right htM, sub_pos]
  -- The amounts are `nS = k nM`, so `R = 1 / (1 + k)`.
  have hnS : nS = k * nM := (div_eq_iff hnM.ne').1 hratio
  have hk₁ : 0 < 1 + k := by linarith
  have hR' : R = 1 / (1 + k) := by
    rw [hR, hnS]
    field_simp
    ring
  have hRpos : 0 < R := by rw [hR']; positivity
  have hkR : k = (1 - R) / R := by
    rw [hR']
    field_simp
    ring
  refine ⟨hkR, hR', ?_, hRpos, ?_, ?_, fun hkpos ↦ ⟨hkR ▸ hkpos, by rw [← hkR]⟩⟩
  · rw [hR', htRk]
    field_simp
  · rw [hR', div_le_one hk₁]
    linarith
  · rw [hR', div_lt_one hk₁]
    constructor <;> intro h <;> linarith

end Domains.Biology.Biochemistry.ChromatographicRetention

# Retention factor and retardation factor

**Retention factor and retardation factor** (IUPAC 1993, Sections 3.7.12, 3.7.12.1 and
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
   `Real.logb 10`.

# Factor two at monopoly quantiles, slice reading

As
`integral_sum_payment_le_two_mul_eagerReserve`, for a mechanism whose payment slice is integrable
at every report `s ≥ 0` (`HasIntegrableReportSlices … (fun _ => Ici 0)`), with interim incentive
compatibility for all types and reports in `[0, ∞)` and individual rationality at type `0`: the
expected revenue is at most `2 · eagerReserveRevenue (Measure.pi ν) r` with `r i` the price at
the largest maximizing quantile of bidder `i`. The slice hypothesis is not used by the proof.

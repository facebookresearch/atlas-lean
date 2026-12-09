# The receipt bound

For a family of measures `ν`, add `ENNReal.ofReal (2 * R_i(1/2))`
for each raw revenue curve `R_i` and the lower integral of `ENNReal.ofReal (min (t i) (t j))`
under `Measure.pi ν` for each ordered pair `i ≠ j`. The sum is in `ℝ≥0∞`. For independent
nonnegative regular probability laws it is finite (`eagerReceiptBound_lt_top`) and bounds the
expected eager receipt at every nonnegative reserve vector (`lintegral_sum_eagerReserve_pay_le`).

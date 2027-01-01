# Properties of the clonal growth fit to serial cancer cell fractions

Serial clonal-growth estimation from purity- and copy-number-corrected CCFs.
For `m = k + 2` strictly increasing visits after treatment starts at time zero, use
`ccfMLE` for the point fractions and `Nᵢ = cᵢ * Aᵢ * V` for absolute sizes. Positive
fractions, counts and volume are required for log kinetics; zero fractions are excluded.
The log-size OLS slope agrees with the two-visit secant, minimizes squared residuals with
an intercept, and has residual standard error `sqrt (RSS / ((m - 2) * S_tt))` when `m > 2`.
This reports the usual residual estimate without asserting confidence-interval coverage.
Back-extrapolation uses the earliest observation, rather than the fitted OLS intercept.
A constant-rate exponential model has affine log size and is recovered exactly. Nonzero
fitted rates give time `log 2 / |r|` to double or halve the fitted trajectory; zero gives none.
Uncertainty is the pushforward of a supplied joint posterior on fraction series, supported
almost surely on positive fractions at most one. No independence across visits is assumed.

A first visit at or after time zero and the ranges of purity, copy number and read counts are the
source's setting, in which `ccfMLE` is a cancer cell fraction and `B` the size at treatment start;
the formulas hold without them.

## Sources

- J. A. Burger, D. A. Landau, A. Taylor-Weiner et al., "Clonal evolution in patients with chronic lymphocytic leukaemia developing resistance to BTK inhibition", Nature Communications 7, 11589 (2016), Methods "ABSOLUTE analysis and clonal evolution mapping" and "Mathematical analysis of clonal kinetics", https://doi.org/10.1038/ncomms11589.

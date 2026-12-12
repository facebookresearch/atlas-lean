# Binomial sampling error of panel-based tumor mutational burden

TMB counts somatic
coding base substitutions and short indels per megabase. Under independent mutation events
with per-base probability `p = τ / 10^6`, a panel of `m > 0` megabases examines exactly the
integer number `n = 10^6 * m` of bases. Its mutation count has law `Bin(ℝ, n, p)` and its
TMB estimator is `M / m`. For true TMB `τ > 0`, the estimator is unbiased, has variance
`τ * (1 - τ / 10^6) / m`, and has coefficient of variation
`sqrt (1 - τ / 10^6) / sqrt (τ * m)`.

The success probability `p` lies in `[0, 1]`, which forces `τ ≤ 10^6`.
The small-probability approximations `Var ≈ τ / m` and `CV ≈ 1 / sqrt (τ * m)` are stated
as relative-error bounds: for every tolerance `ε ≥ 0`, if `p ≤ ε`, each relative error
is at most `ε`. The exact CV formula gives inverse-square-root dependence on panel size
for fixed TMB; the approximate formula has that dependence on the expected count `τ * m`.
The source's observations near half a megabase concern simulated panels.

## Sources

- Z. R. Chalmers et al., "Analysis of 100,000 human cancer genomes reveals the landscape of tumor mutational burden", Genome Medicine 9 (2017), 34, Methods, "WES analysis of TCGA data" and "Tumor mutational burden", https://doi.org/10.1186/s13073-017-0424-2.

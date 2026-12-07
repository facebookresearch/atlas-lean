# Poisson Cusum likelihood Ratio

For Poisson counts with positive means `μ₀ < μ₁`, write `a = log (μ₁ / μ₀)` and
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)`, and let `h > 0` and `0 < γ ≤ 1`. Then `0 < a`,
`μ₀ < k < μ₁`, and for every count `m` the log-ratio of the Poisson point masses at `m` is
`m * a - (μ₁ - μ₀)`. The Poisson laws are mutually absolutely continuous, `llr` of the `μ₁` law
against the `μ₀` law at `m` equals that log-ratio, Page's likelihood-ratio CUSUM `pageCusum` is
`a` times `countCusum k`, and its first time `n ≥ 1` strictly above `a * h` is the first time
`n ≥ 1` with `countCusum k` strictly above `h`. The count-CUSUM alarm time is the first `n ≥ 1`
with `countCusum k n y > h`, or `⊤` if there is none. The EWMA has the closed form
`ewma γ n y = ∑_{i < n} γ (1 - γ)^(n - 1 - i) y i`, and its alarm time is the first `n ≥ 1`
with `ewma γ n y > h`, or `⊤` if there is none.

## Sources

- C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics", Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based Methods for Epidemic Surveillance", subsection "Statistical process control methods including cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods": the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and the EWMA recursion and alarm. The source does not prove `μ₀ < k < μ₁`, the identity with Page's CUSUM, the log-likelihood-ratio formula, mutual absolute continuity or the EWMA closed form.

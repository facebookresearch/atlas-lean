# Poisson Cusum likelihood Ratio

For Poisson counts with positive means `μ₀ < μ₁`, the single-observation log-likelihood
ratio is `y * log (μ₁ / μ₀) - (μ₁ - μ₀)`. The reference
`k = (μ₁ - μ₀) / (log μ₁ - log μ₀)` lies strictly between the means. Page's likelihood-ratio
CUSUM equals the count CUSUM multiplied by the positive factor `a = log (μ₁ / μ₀)`; its strict
alarm threshold is correspondingly `a * h`. Both alarms occur at the first positive time
with statistic strictly above the threshold, or at `⊤` if there is no such time.

The EWMA alternative with `0 < γ ≤ 1` has geometric past-observation weights and a strict
alarm threshold `h`. Both recurrences start at zero, and coordinate `y n` represents `y_{n+1}`.
The hypothesis `0 < μ₀`, implicit in the finite Poisson likelihood-ratio formula, is explicit
here; together with `μ₀ < μ₁` it excludes the zero-mean boundary. Mutual absolute continuity
of the Poisson laws is a conclusion, not an additional assumption on the means.

## Sources

- C. I. Siettos and L. Russo, "Mathematical modeling of infectious disease dynamics", Virulence 4 (2013), 295–306, https://doi.org/10.4161/viru.24041, section "Statistical-Based Methods for Epidemic Surveillance", subsection "Statistical process control methods including cumulative sum (CUSUM) charts and exponentially weighted moving average (EWMA)-based methods": the CUSUM recursion and alarm, the likelihood-ratio reference value and its Poisson form, and the EWMA recursion and alarm.

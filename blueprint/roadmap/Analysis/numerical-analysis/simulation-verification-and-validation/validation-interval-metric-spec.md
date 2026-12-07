# Simulation verification and validation

Confidence-interval validation metric at one operating condition. For a fixed deterministic
prediction `model` and the first `n ≥ 2` experimental measurements, the estimated error is
`model - sampleMean x` and the true error is `model - μ`, where `μ` is the population mean.
The interval is centered at the estimate with half-width `t * sampleStdDev x / √n`, using the
upper `α/2` Student t critical point with `n - 1` degrees of freedom, for `0 < α < 1`.
It is the reflection of the chemistry t-interval and has the same coverage event.

For i.i.d. measurements with finite, positive variance its coverage tends to `1 - α`.
For the nondegenerate normal model, coverage is exactly `1 - α` at every `n ≥ 2`;
both endpoint events have probability zero, so strict and closed intervals have equal coverage.
The source's 90 percent interval is the instance `α = 1 / 10`.

The model prediction is treated as exact after solution verification. Experimental bias is
included in the referent `μ`; the metric does not detect it or decide adequacy for an intended
use. The displayed half-width expresses symmetry and the `s / √n` scale, without asserting
monotonicity of the intervals across realized samples.

## Sources

- W. L. Oberkampf and M. F. Barone, *Measures of Agreement Between Computation and Experiment: Validation Metrics*, SAND2005-4302 (2005), §4.1.1–4.1.2, equations (7), (9), (14), and (15); *Journal of Computational Physics* 217(1) (2006), 5–36, doi:10.1016/j.jcp.2006.03.037. <https://www.osti.gov/servlets/purl/876365>

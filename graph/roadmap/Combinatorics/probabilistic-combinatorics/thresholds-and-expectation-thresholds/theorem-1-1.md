# Thresholds versus fractional expectation-thresholds

With $K=12/\ln 2$, for every finite set $X$ and every increasing family
$\mathcal F\subseteq 2^X$ whose largest minimal member has size $\ell(\mathcal F)\ge 2$,

$$
p_c(\mathcal F)\le K\,q_f(\mathcal F)\ln\ell(\mathcal F).
$$

Here $p_c$ is the threshold, $q_f$ is the fractional expectation-threshold, and $\ln$ is the
natural logarithm. The same $K$ serves every $X$ and every $\mathcal F$.

## Remarks

- [Reduction from the uniform integral bound](threshold-le-of-integral-bound.md)
- [The coefficient for conversion from the integral bound](k.md)

## Sources

- Keith Frankston, Jeff Kahn, Bhargav Narayanan and Jinyoung Park, [*Thresholds versus fractional expectation-thresholds*](https://arxiv.org/abs/1910.13433v2), arXiv:1910.13433v2, §1, Theorem 1.1, p. 1; published in Ann. of Math. 194(2) (2021). The original result gives an unspecified universal constant. The choice $K=12/\ln 2$ for $\ell(\mathcal F)\ge 2$ follows from the Park–Vondrák integral estimate by `threshold_le_of_integral_bound`.

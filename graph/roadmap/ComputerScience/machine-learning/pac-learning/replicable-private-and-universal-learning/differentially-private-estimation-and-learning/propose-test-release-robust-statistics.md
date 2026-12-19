# Differential privacy and robust statistics: propose-test-release

Robust estimators whose local sensitivity is small on typical data, like the interquartile range, trimmed mean and median, can be released with $(\varepsilon,\delta)$-differential privacy via propose-test-release.

Let $f$ be a measurable real statistic of databases $x \in \mathcal{D}^n$ with Hamming distance $d$, $LS_f(y) = \max_{d(y,y') = 1}|f(y) - f(y')|$, $b > 0$ a proposed sensitivity bound, and

$$
A_b(x) = \inf\{d(x, y) : LS_f(y) > b\} \in \{0, 1, 2, \dots\} \cup \{+\infty\},
$$

with $\inf\emptyset = +\infty$.

**Theorem (Dwork-Lei).** For $\varepsilon > 0$ and $\delta \in (0,1)$, the propose-test-release mechanism — draw independent $Z_1, Z_2 \sim \operatorname{Lap}(1)$; if $A_b(x) + Z_1/\varepsilon \le \ln(1/\delta)/\varepsilon$ output "no reply", otherwise output $f(x) + bZ_2/\varepsilon$ (when $A_b(x) = +\infty$ the test always passes) — is $(2\varepsilon, \delta)$-differentially private for every measurable $f$ and every $b > 0$. The source applies the framework, with privately chosen scales, to the interquartile range, the $\alpha$-trimmed mean, the median and robust regression coefficients, and shows under its distributional assumptions (for example positive continuous densities at the relevant quantiles) that the resulting estimators reply with probability tending to one and converge to the population robust functionals.

## Expansion

$A_b$ has sensitivity $1$, so its noisy version is private; if the test passes, then with probability at least $1 - \delta$ the database is at distance more than one from any database with local sensitivity above $b$, so all neighbors have sensitivity at most $b$ and Laplace noise of scale $b/\varepsilon$ suffices; composition gives $(2\varepsilon, \delta)$. For robust statistics, typical data are far from high-sensitivity databases because robust functionals change little when a few points move, which is quantified via the empirical quantile process. A good expansion adds pages for the distance-to-instability function and the analysis of the interquartile range.

## Depends on

- [Approximate differential privacy for discrete mechanisms](../../../../cryptography/approximate-differential-privacy/is-approx-dp.md)
- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)

## Proof depends on

- [The Laplace mechanism is differentially private](../../../../cryptography/laplace-and-exponential-mechanisms/laplace-mechanism-differentially-private.md)
- [Advanced composition](../../../../cryptography/differential-privacy/differentially-private-pi-advanced.md)
- [Smooth sensitivity and sample-and-aggregate](smooth-sensitivity-framework.md)

## Sources

- Cynthia Dwork, Jing Lei, *Differential privacy and robust statistics*, Proceedings of the 41st ACM Symposium on Theory of Computing (STOC 2009) (2009), Theorems 3.1 and 4.1 (propose-test-release framework and its robust-statistics applications). <https://doi.org/10.1145/1536414.1536466>

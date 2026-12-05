# Ajtai–Micciancio–Regev worst-case to average-case reduction for SIS

Solving average-case Euclidean SIS with non-negligible probability yields a probabilistic polynomial-time solver for worst-case $\mathrm{SIVP}_\gamma$ and $\mathrm{GapSVP}_\gamma$ on arbitrary $n$-dimensional lattices with $\gamma = \widetilde{O}(\beta \sqrt{n})$.

Let $n \ge 1$, let $m = m(n) = \mathrm{poly}(n)$ with $m \ge 1$, let $\beta = \beta(n) = \mathrm{poly}(n)$ with $\beta > 0$, and let $q = q(n)$ be a prime modulus satisfying

$$
q \ge \beta \sqrt{n} \cdot \omega(\sqrt{\log n}).
$$

Set $\gamma(n) = \beta \sqrt{n} \cdot \omega(\sqrt{\log n})$. If there exists a probabilistic polynomial-time algorithm solving average-case $\ell_2\text{-}\mathrm{SIS}_{n, m, q, \beta}$ with non-negligible probability over a uniformly random $A \in \mathbb{Z}_q^{n \times m}$, then there exists a probabilistic polynomial-time algorithm solving worst-case $\mathrm{SIVP}_\gamma$ and $\mathrm{GapSVP}_\gamma$ on every full-rank $n$-dimensional lattice $L \subset \mathbb{R}^n$.

## Proof sketch

By the smoothing-parameter bound $\eta_\varepsilon(L) \le \lambda_n(L) \cdot \omega(\sqrt{\log n})$ (explicitly $\sqrt{\ln(2n(1 + 1/\varepsilon))/\pi} \cdot \lambda_n(L)$), any basis $S$ of $L$ with $\|\widetilde{S}\| > 8 \gamma \lambda_n(L)$ supports discrete Gaussian sampling at width $s = \|S\| / (\beta \sqrt{n})$ strictly above $\eta_\varepsilon(L)$ on the refined lattice $q^{-1} L$. Applying the Micciancio–Regev combining step turns $m$ independent samples into a statistically near-uniform SIS challenge $C \in \mathbb{Z}_q^{n \times m}$; an SIS solution $z \ne 0$ with $\|z\|_2 \le \beta$ produces a nonzero vector $v = \sum_i z_i y_i \in L$ of norm strictly shorter than $\|S\|/2$ with non-negligible probability, implementing an incremental GDD oracle. Iterating the incremental GDD basis-shortening step halves the longest vector norm polynomially many times until $\|S\| \le \gamma \lambda_n(L)$, solving $\mathrm{SIVP}_\gamma$ (and hence $\mathrm{GapSVP}_\gamma$).

## Depends on

- [The short integer solution problem in the Euclidean norm](../../lattice-and-code-based-cryptography/lattice-problems/sis-euclidean-norm.md)
- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)

## Proof depends on

- [The short integer solution problem in the Euclidean norm](../../lattice-and-code-based-cryptography/lattice-problems/sis-euclidean-norm.md)
- [Approximate lattice problems GapSVP and SIVP](gapsvp-and-sivp.md)
- [Micciancio–Regev combining step: uniform SIS queries from Gaussian lattice samples](../../lattice-and-code-based-cryptography/lattice-problems/micciancio-regev-combining-step.md)
- [Shortening a set of independent vectors with an incremental GDD oracle](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/incgdd-basis-shortening-step.md)
- [Smoothing parameter bound from the n-th successive minimum](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter-successive-minimum-bound.md)
- [A Gaussian reduced modulo a lattice is close to uniform](../../lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/gaussian-modulo-lattice-is-close-to-uniform.md)

## Sources

- M. Ajtai, "Generating hard instances of lattice problems", *STOC 1996*, pp. 99–108 ([DOI 10.1145/237814.237838](https://doi.org/10.1145/237814.237838)).
- D. Micciancio and O. Regev, "Worst-Case to Average-Case Reductions Based on Gaussian Measures", *SIAM Journal on Computing* 37(1), 2007, Theorem 5.13 ([DOI 10.1137/s0097539705447360](https://doi.org/10.1137/s0097539705447360)).
- C. Gentry, C. Peikert, and V. Vaikuntanathan, "Trapdoors for Hard Lattices and New Cryptographic Constructions", *STOC 2008*, Proposition 5.2 ([DOI 10.1145/1374376.1374407](https://doi.org/10.1145/1374376.1374407)).

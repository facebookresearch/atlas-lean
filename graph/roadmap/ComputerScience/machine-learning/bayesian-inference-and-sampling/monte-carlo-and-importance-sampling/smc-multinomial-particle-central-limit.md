# Central limit theorem for sequential Monte Carlo particle approximations

Fix $2\le n\le p$ in the sequential Monte Carlo sampler with multinomial resampling at every iteration. Use the path test classes $\Phi_s$ and assume $1\in\Phi_s$ for $1\le s\le n$. Let $f:E\to\mathbb R$ be measurable with $x_{1:n}\mapsto f(x_n)$ in $\Phi_n$. Put $m=\pi_n(f)$. For $1\le k<n$ define

$$
H_k(x_k)=\int_{E^{n-k}}(f(x_n)-m)\pi_n(x_n)
\prod_{j=k}^{n-1} L_j(x_{j+1},x_j)\,dx_{k+1:n},
\qquad H_n(x_n)=\pi_n(x_n)(f(x_n)-m).
$$

Thus $H_k$ uses the marginal of the **time $n$ path target**, not the time $k$ target, to weight the conditional mean of the centered test. The weighted particle estimate before resampling at time $n$ satisfies, as $N\to\infty$,

$$
\sqrt N\bigl(\pi_n^N(f)-m\bigr)\ \Rightarrow\ \mathcal N(0,\sigma_n^2(f)),
$$

where the finite asymptotic variance is

$$
\sigma_n^2(f)=\int_E\frac{H_1(x)^2}{\eta_1(x)}\,dx
+\sum_{k=2}^n\int_{E^2}
\frac{H_k(y)^2 L_{k-1}(y,x)^2}{\pi_{k-1}(x)K_k(x,y)}\,dx\,dy.
$$

Each integral of a quotient runs over the positive denominator set. For $n=2$ the sum has only its terminal term. The arrow denotes convergence in distribution, with a point mass at zero for zero variance.

## Depends on

- [Sequential Monte Carlo samplers](sequential-monte-carlo-samplers.md)
- [Weighted particle approximation of a sequential Monte Carlo target](smc-weighted-particle-approximation.md)
- [Recursive moment conditions for sequential Monte Carlo path tests](smc-path-test-classes.md)
- [Measurable function](../../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md)
- [Product σ-algebra of a family of measurable spaces](../../../../MeasureTheory/measurable-spaces/constructions-of-measurable-spaces/measurable-space-pi.md)
- [Gaussian (normal) distribution on the real line](../../../../Probability/distributions/continuous/gaussian-and-log-normal-laws/normal-distribution-on-the-real-line/gaussian-distribution-on-the-real-line.md)
- [Convergence in distribution through bounded continuous functions](../../../../Probability/convergence-of-measures/convergence-in-distribution-and-bounded-continuous-functions/weak-convergence-bounded-continuous.md)

## Proof depends on

- [Central limit theorem for weighted path averages under multinomial resampling](smc-path-average-central-limit.md)
- [Weighted transitions recover the backward path integral](smc-backward-integral-identity.md)
- [Tonelli's theorem for iterated integrals](../../../../MeasureTheory/integration/product-measures-and-iterated-integrals/iterated-integrals/lintegral-lintegral-swap.md)

## Sources

- P. Del Moral, A. Doucet and A. Jasra, [*Sequential Monte Carlo samplers*](https://www.stats.ox.ac.uk/~doucet/delmoral_doucet_jasra_sequentialmontecarlosamplersJRSSB.pdf), J. R. Stat. Soc. B 68 (2006), 411–436, published article (authors’ copy), §§3.2.1 and 3.4, (13), (33) and Proposition 2, (37), pp. 418, 422–423; Appendix A.2, (43)–(44), pp. 434–435. This is the particle expectation limit with resampling, using the Chopin alternative for integrability.
- N. Chopin, [*Central limit theorem for sequential Monte Carlo methods and its application to Bayesian inference*](https://arxiv.org/pdf/math/0508594v1), Ann. Statist. 32 (2004), no. 6, 2385–2411, published article read in its IMS electronic reprint arXiv:math/0508594v1 (reprint pagination), §2.3, Theorem 1 and (6), (9)–(10), pp. 7–9, for the moment hypotheses and weighted limit.

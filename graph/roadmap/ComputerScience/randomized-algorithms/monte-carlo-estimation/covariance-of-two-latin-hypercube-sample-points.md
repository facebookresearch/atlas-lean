# Covariance of two points of a Latin hypercube sample

For each $n \ge 2$ let $X_{1n}, \dots, X_{nn}$ be a [Latin hypercube sample](latin-hypercube-sample.md) of $n$ points in $[0,1)^d$, and let $f$ be square integrable on $[0,1)^d$ with $\mu = \int_{[0,1]^d} f(x)\,dx$. For $1 \le k \le d$ let $g_k(x_k) = \int f(x)\,dx_{-k}$ be the integral of $f$ over the coordinates other than $x_k$, defined for almost every $x_k \in [0,1)$. Then, as $n \to \infty$,

$$\operatorname{Cov}\bigl(f(X_{1n}), f(X_{2n})\bigr) = \frac{d\,\mu^2}{n} - \frac1n \sum_{k=1}^d \int_0^1 g_k(t)^2\,dt + o\!\left(\frac1n\right).$$

Stein's Appendix A proves this when each $g_k^2$ is Riemann integrable; for the general case it says that the details are available from the author.

## Depends on

- [Latin hypercube sample](latin-hypercube-sample.md)

## Sources

- M. Stein, Large sample properties of simulations using Latin hypercube sampling, *Technometrics* 29 (1987), 143–151, <https://www.stat.cmu.edu/technometrics/80-89/VOL-29-02/v2902143.pdf>: §3, Theorem 1 (p. 144); Appendix A (pp. 148–149), the joint density of two points of the sample, the expansion (A.3), the limit (A.4), and the reduction from independent components with arbitrary marginals to uniform ones.

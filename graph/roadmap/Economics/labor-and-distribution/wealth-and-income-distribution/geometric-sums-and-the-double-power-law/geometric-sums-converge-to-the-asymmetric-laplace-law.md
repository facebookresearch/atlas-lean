
# Geometric sums converge to the asymmetric Laplace law

Let $(X_n)_{n \ge 1}$ be integrable real random variables with mean zero on a probability space, whose normalized partial sums satisfy the central limit theorem

$$\frac{1}{\sqrt N} \sum_{n=1}^N X_n \xrightarrow{d} \mathcal N(0, \sigma^2) \qquad (N \to \infty)$$

for some $\sigma > 0$. Let $(a_n)$ be real numbers with $\frac{1}{N} \sum_{n=1}^N a_n \to a$. For $p \in (0, 1)$, let $\nu_p$ be a [geometric random variable](asymmetric-laplace-and-double-pareto-distributions.md) with mean $1/p$, independent of $(X_n)$. Then, as $p \to 0$,

$$S_p = \sqrt p \sum_{n=1}^{\nu_p} \bigl(X_n + \sqrt p\, a_n\bigr) \xrightarrow{d} \mathrm{AL}(0, a, \sigma).$$

## Depends on

- [Asymmetric Laplace and double Pareto distributions](asymmetric-laplace-and-double-pareto-distributions.md)
- [The asymmetric Laplace law is a normal mixture over an exponential time](the-asymmetric-laplace-law-is-a-normal-mixture-over-an-exponential-time.md)

## Proof depends on

- [The asymmetric Laplace law is a normal mixture over an exponential time](the-asymmetric-laplace-law-is-a-normal-mixture-over-an-exponential-time.md): the limit law equals that of $\sqrt W \sigma Z + a W$.
- Mathlib (pinned), `MeasureTheory.TendstoInDistribution.add_of_tendstoInMeasure_const` and `MeasureTheory.TendstoInDistribution.continuous_comp` in `Mathlib/MeasureTheory/Function/ConvergenceInDistribution.lean`: convergence in distribution under deterministic affine maps with converging coefficients.
- Mathlib (pinned), `MeasureTheory.tendsto_integral_of_dominated_convergence` in `Mathlib/MeasureTheory/Integral/DominatedConvergence.lean`: dominated convergence.

*Exponential time.* For $w > 0$ let $N_p(w) = \lceil -w/\log(1 - p) \rceil$. If $W$ is standard exponential, then for $n \ge 1$,

$$\mathbb P(N_p(W) = n) = \mathbb P\bigl((n - 1)(-\log(1 - p)) < W \le n(-\log(1 - p))\bigr) = (1 - p)^{n-1} - (1 - p)^n = (1 - p)^{n-1} p.$$

As $p \to 0$, $-\log(1 - p)/p \to 1$, so for each $w > 0$, $N_p(w) \to \infty$ and $p N_p(w) \to w$.

*Conditional limit.* Write $S_{p, N} = \sqrt p \sum_{n \le N} (X_n + \sqrt p\, a_n)$, $T_N = N^{-1/2} \sum_{n \le N} X_n$ and $\bar a_N = N^{-1} \sum_{n \le N} a_n$, so that

$$S_{p, N} = \sqrt{p N}\; T_N + p N\, \bar a_N.$$

Fix $w > 0$ and put $N = N_p(w)$. Since $N_p(w) \to \infty$, $T_{N_p(w)} \to \mathcal N(0, \sigma^2)$ in distribution. The coefficients $\sqrt{p N_p(w)} \to \sqrt w$ and $p N_p(w)\, \bar a_{N_p(w)} \to w a$ are deterministic, so $S_{p, N_p(w)} \to \sqrt w\, \sigma Z + w a$ in distribution.

*Mixing.* Fix a bounded continuous $f$. By the independence of $\nu_p$ and $(X_n)$, and since $\nu_p$ has the law of $N_p(W)$,

$$\mathbb E f(S_p) = \sum_{n \ge 1} (1 - p)^{n-1} p\; \mathbb E f(S_{p, n}) = \int_0^\infty \mathbb E f\bigl(S_{p, N_p(w)}\bigr)\, e^{-w}\, dw.$$

The integrand is bounded by $\sup |f|$ and converges for every $w > 0$ to $\mathbb E f(\sqrt w \sigma Z + w a)$. By dominated convergence, $\mathbb E f(S_p) \to \mathbb E f(\sqrt W \sigma Z + a W)$, which is the expectation of $f$ under $\mathrm{AL}(0, a, \sigma)$ by [the mixture page](the-asymmetric-laplace-law-is-a-normal-mixture-over-an-exponential-time.md).

## Sources
- A. A. Toda, "Incomplete market dynamics and cross-sectional distributions", *Journal of Economic Theory* 154:310–348, 2014, <https://doi.org/10.1016/j.jet.2014.09.015> (version read: the author's version deposited in an institutional repository, dated February 4, 2015; its numbering may differ from the journal article): Section 5.1, Theorem 5.1, and its proof in the Appendix. The source assumes zero-mean $X_n$ satisfying the central limit theorem; this page states the same hypotheses and takes $\sigma > 0$.

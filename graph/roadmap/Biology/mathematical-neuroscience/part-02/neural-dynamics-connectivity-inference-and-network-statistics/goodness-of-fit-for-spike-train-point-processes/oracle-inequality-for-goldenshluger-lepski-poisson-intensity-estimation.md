# Oracle inequality for Goldenshluger–Lepski Poisson intensity estimation

**Setting.** Let $T_{\max} > 0$ and $n \ge 1$. $n$ i.i.d. Poisson processes on $[0, T_{\max}]$ with a nonnegative intensity $\lambda \in L^1\cap L^\infty$ that vanishes almost everywhere outside $[0, T_{\max}]$ are observed and superposed into $N^{a,n}$. For a measurable kernel $K \in L^1 \cap L^2$ with $\int K = 1$ and a bandwidth $h$, $K_h = h^{-1}K(\cdot/h)$ and $\hat\lambda^{K_h}_n(x) = \frac1n\sum_{T\in N^{a,n}}K_h(x - T)$.

**Estimator.** For bandwidths $h, h'$ in a finite set $\mathcal H$ let $\hat\lambda^{h,h'}_n = K_h\star\hat\lambda^{K_{h'}}_n$, fix $\eta > 0$, write $\mathrm{pen}(h) = \frac{(1+\eta)(1+\|K\|_1)\|K\|_2\sqrt{N^{a,n}([0,T_{\max}])}}{n\sqrt h}$, and set

$$A(h) = \sup_{h'\in\mathcal H}\big\{\|\hat\lambda^{h,h'}_n - \hat\lambda^{K_{h'}}_n\|_2 - \mathrm{pen}(h')\big\}_+, \qquad \hat h = \arg\min_{h\in\mathcal H}\{A(h) + \mathrm{pen}(h)\}, \qquad \hat\lambda^{GL}_n = \hat\lambda^{K_{\hat h}}_n.$$

**Theorem.** If $\mathcal H$ is a nonempty subset of $\{D^{-1} : D = 1,\dots,D_{\max}\}$ with $D_{\max} = \lfloor\delta n\rfloor$, $\delta > 0$, and $\|\lambda\|_\infty < \infty$, then a measurable choice of $\hat h$ exists, and every measurable choice satisfies

$$E\|\hat\lambda^{GL}_n - \lambda\|_2^2 \le C_1\inf_{h\in\mathcal H}\Big\{\|K_h\star\lambda - \lambda\|_2^2 + \frac{\|\lambda\|_1}{nh}\|K\|_2^2\Big\} + C_2\,n^{-1},$$

with positive constants $C_1$ depending only on $\|K\|_1, \eta$ and $C_2$ only on $\delta, \eta, \|K\|_1, \|K\|_2, \|\lambda\|_1, \|\lambda\|_\infty$. In particular, for $\mathcal H = \{1/D : 1 \le D \le \lfloor \delta n \rfloor\}$ and a kernel $K$ of order at least $r$, if the $r$-th derivative of $\lambda$ is in $L^2$, the estimator attains the rate $n^{-2r/(2r+1)}$ without knowing $r$.

## Remarks

The source's claims beyond the statement above. P. Reynaud-Bouret, V. Rivoirard, F. Grammont and C. Tuleau-Malot (2014), Section 3.1, Eq. (11): “$E\|\hat\lambda^{K_h}_n-\lambda\|_2^2=\|K_h\star\lambda-\lambda\|_2^2+\frac{\|\lambda\|_1}{nh}\|K\|_2^2$, (11) which is classically interpreted as a bias-variance decomposition.” Section 3.2.1: “The bias-variance decomposition shows that the parameter $\bar h$ which minimizes the right-hand side of (11) with respect to $h\in\mathcal H$ is the best possible choice. It is called the oracle bandwidth: since it depends on $\lambda(\cdot)$, it cannot be used in practice.”

## Expansion

$A(h)$ estimates the bias of bandwidth $h$ by comparing doubly smoothed and singly smoothed estimates, after subtracting the stochastic fluctuation level of each comparison; $\mathrm{pen}(h)$ is a data-driven version of the standard deviation, since $\|K\|_2^2N^{a,n}([0,T_{\max}])/(n^2h)$ is unbiased for the variance term. Concentration inequalities for Poisson functionals control the suprema uniformly over the at most $\delta n$ bandwidths, which is why the remainder is $O(n^{-1})$. The estimates feed the cumulated time-rescaling test, whose plug-in condition requires the intensity to be estimated at a rate faster than $p^{-1/2}$ on a disjoint sample; for Hawkes processes the analogous role is played by least-squares and Lasso estimates of the spontaneous rate and interaction functions.

Statement prerequisites:

- [Poisson process](../../../../../Probability/point-processes/poisson-processes/is-poisson-process.md)
- [Superposition](../../../../../Probability/point-processes/poisson-processes/add.md)

## Sources

- P. Reynaud-Bouret, V. Rivoirard, F. Grammont, C. Tuleau-Malot, "Goodness-of-fit tests and nonparametric adaptive estimation for spike train analysis", Journal of Mathematical Neuroscience 4 (2014) 3, Section 3.2.1, Eqs (11)–(13) and Theorem 2, <https://doi.org/10.1186/2190-8567-4-3>, PMCID PMC4021619.

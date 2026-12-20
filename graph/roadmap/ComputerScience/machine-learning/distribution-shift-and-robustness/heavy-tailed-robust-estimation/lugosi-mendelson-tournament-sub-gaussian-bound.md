# Sub-Gaussian optimality of the Lugosi–Mendelson median-of-means tournament

Under only finite second moments, the Lugosi–Mendelson median-of-means tournament estimator achieves the sub-Gaussian bound $\max\bigl(960\sqrt{\operatorname{Tr}(\Sigma)/n},\, 240\sqrt{\|\Sigma\|_{\mathrm{op}}\log(2/\delta)/n}\bigr)$ with probability at least $1 - \delta$.

Let $d \ge 1$ and $n \ge 1$ be integers, and let $X_1, \dots, X_n$ be i.i.d. random vectors in $\mathbb{R}^d$ with mean $\mu \in \mathbb{R}^d$ and finite covariance matrix $\Sigma$. For any $\delta \in (0, 1)$, let $k = \lceil 200 \log(2/\delta) \rceil$ (assuming $k \le n$). Then the Lugosi–Mendelson median-of-means tournament estimator $\hat{\mu}_{\mathrm{LM}} \in \arg\min_{a \in \mathbb{R}^d} \operatorname{radius}(T_a)$ with $k$ disjoint blocks of size $m = \lfloor n/k \rfloor$ satisfies, with probability at least $1 - \delta$,

$$
\|\hat{\mu}_{\mathrm{LM}} - \mu\|_2 \le \max\left(960 \sqrt{\frac{\operatorname{Tr}(\Sigma)}{n}},\; 240 \sqrt{\frac{\|\Sigma\|_{\mathrm{op}} \log(2/\delta)}{n}}\right).
$$

This decouples the dimension-dependent trace term $\sqrt{\operatorname{Tr}(\Sigma)/n}$ from the confidence term $\sqrt{\|\Sigma\|_{\mathrm{op}}\log(2/\delta)/n}$ with no moment assumption beyond order two, and holds identically in separable Hilbert spaces whenever $\operatorname{Tr}(\Sigma) < \infty$.

## Depends on

- [Lugosi–Mendelson median-of-means tournament estimator](median-of-means-tournament-estimator.md)
- [Sub-Gaussian mean estimation criterion](sub-gaussian-mean-estimation-criterion.md)
- [Covariance matrix of a random vector](../../../../Probability/moments/variances-and-covariances/covariance-matrices/cov-matrix.md)

## Proof depends on

- [Lugosi–Mendelson median-of-means tournament estimator](median-of-means-tournament-estimator.md)
- [Chebyshev's inequality](../../../../Probability/moments/variances-and-covariances/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)
- [Sub-Gaussian deviation bound for univariate median-of-means](univariate-median-of-means-sub-gaussian-bound.md)

## Expansion

A complete expansion breaks the Lugosi–Mendelson proof into three reusable components:

1. **Deterministic radius reduction.** Show that on the event $\operatorname{radius}(T_\mu) \le r$ (equivalently, every $x$ with $\|x - \mu\|_2 > r$ loses the majority block comparison against $\mu$), any minimizer $\hat{\mu}_{\mathrm{LM}}$ of $\operatorname{radius}(T_a)$ lies in $T_\mu$ or satisfies $\operatorname{radius}(T_{\hat{\mu}_{\mathrm{LM}}}) \le r$, whence $\|\hat{\mu}_{\mathrm{LM}} - \mu\|_2 \le r$ (Theorem 9 of the survey).
2. **Smooth indicator relaxation and bounded-differences concentration.** Rewrite $\|Z_j - x\|_2^2 - \|Z_j - \mu\|_2^2 = \|x - \mu\|_2^2 - 2\langle Z_j - \mu, x - \mu \rangle$, majorize $\mathbf{1}\{\langle Z_j - \mu, u \rangle \ge r/2\}$ by a Lipschitz ramp $\phi$, apply McDiarmid's bounded-differences inequality over $u \in \mathbb{S}^{d-1}$, and bound per-block probabilities by Chebyshev via $\operatorname{Var}(\langle Z_j, u \rangle) \le \|\Sigma\|_{\mathrm{op}} / m$.
3. **Symmetrization and contraction.** Bound the expected supremum over $\mathbb{S}^{d-1}$ via Rademacher symmetrization, Talagrand's contraction lemma, and Cauchy–Schwarz to yield the $\sqrt{\operatorname{Tr}(\Sigma)/n}$ term.

## Sources

- G. Lugosi and S. Mendelson, *Sub-Gaussian estimators of the mean of a random vector*, The Annals of Statistics 47(2) (2019), 783–794, Theorem 1. <https://doi.org/10.1214/17-AOS1639>
- G. Lugosi and S. Mendelson, *Mean estimation and regression under heavy-tailed distributions: a survey*, Foundations of Computational Mathematics 19(5) (2019), 1145–1190, Theorem 8 and Theorem 9. <https://doi.org/10.1007/s10208-019-09427-x>

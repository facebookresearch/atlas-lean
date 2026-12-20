# Surrogate regret bounds for bipartite ranking via strongly proper losses

For strongly proper composite losses with an increasing link, the AUC ranking regret of a scoring function is bounded by the square root of its excess loss, so minimizing logistic or exponential loss is AUC-consistent.

**Theorem (Agarwal).** Let $(X,Y)$ be distributed on $\mathcal X\times\{-1,1\}$ with $p=\mathbb P(Y=1)\in(0,1)$ and $\eta(x)=\mathbb P(Y=1\mid X=x)$. For a scoring function $f:\mathcal X\to\mathbb R$ let the AUC ranking risk be

$$
\operatorname{er}(f)=\frac{1}{p(1-p)}\,\mathbb E\Big[\eta(X)\big(1-\eta(X')\big)\Big(\mathbf 1\{f(X)<f(X')\}+\tfrac12\mathbf 1\{f(X)=f(X')\}\Big)\Big]
$$

for independent copies $X,X'$, and $\operatorname{regret}(f)=\operatorname{er}(f)-\inf_g\operatorname{er}(g)$. Let $\ell$ be a $\lambda$-strongly proper composite loss whose link $\psi$ is strictly increasing and invertible (so its conditional excess risk at the estimate $\hat\eta$ is at least $\tfrac\lambda2(\eta-\hat\eta)^2$). Then for every measurable $f$ with values in the range of $\psi$,

$$
\operatorname{regret}(f)\le\frac{1}{p(1-p)}\sqrt{\frac{2}{\lambda}}\,\sqrt{R_\ell(f)-R_\ell^*},
$$

where $R_\ell(f)=\mathbb E\,\ell(Y,f(X))$ and $R_\ell^*$ is its infimum. For a strictly decreasing link the same bound holds after ranking by $\psi^{-1}\circ f$ instead of $f$. The logistic, exponential and squared losses (with their standard increasing links) are strongly proper composite, so their consistent minimizers are AUC-consistent.

## Expansion

Define strongly proper losses through $\lambda$-strong concavity of their conditional Bayes risk. Because $\psi$ is strictly increasing, ranking by $f$ is the same as ranking by $\hat\eta=\psi^{-1}\circ f$, so the AUC regret of $f$ equals that of $\hat\eta$, which is at most $\frac{1}{p(1-p)}\mathbb E|\eta(X)-\hat\eta(X)|$. Bound this $L^1$ distance by the $L^2$ distance and the latter by strong properness. A decreasing link reverses the ranking, which is why monotonicity is required.

## Depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Strict propriety and strict convexity for regular scores (negated losses)](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-strictly-proper-iff-exists-strict-con-2.md)

## Proof depends on

- [Empirical AUC equals the Mann–Whitney statistic with ties](../../../../Probability/hypothesis-testing/rank-and-permutation-tests/mann-whitney-statistic-and-roc-area/empirical-auc-eq-mann-whitney-u.md)
- [Strict propriety and strict convexity for regular scores (negated losses)](../../../../GameTheory/mechanism-design/proper-scoring-rules/is-strictly-proper-iff-exists-strict-con-2.md)

## Sources

- S. Agarwal, *Surrogate regret bounds for bipartite ranking via strongly proper losses*, Journal of Machine Learning Research 15 (2014), Sections 3–5. [https://jmlr.org/papers/v15/agarwal14b.html](https://jmlr.org/papers/v15/agarwal14b.html)

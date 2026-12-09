# Hansen optimal GMM weighting matrix and asymptotic efficiency bound

Among all positive-definite GMM weighting matrices $W$, choosing $W^* = \Omega^{-1}$ (the inverse moment covariance matrix) minimizes the asymptotic covariance matrix in the Loewner positive-semidefinite order, attaining the sharp bound $(G^\top \Omega^{-1} G)^{-1}$.

Let $G \in \mathbb{R}^{m \times k}$ have full column rank $k$, let $\Omega \in \mathbb{R}^{m \times m}$ be symmetric positive definite, and let $V(W) = (G^\top W G)^{-1} G^\top W \Omega W G (G^\top W G)^{-1}$ be the [GMM asymptotic covariance matrix](gmm-asymptotic-normality.md) for any symmetric positive-definite weighting matrix $W \in \mathbb{R}^{m \times m}$.

**Theorem (Hansen 1982, Theorem 3.2).** For every symmetric positive-definite $W \in \mathbb{R}^{m \times m}$,

$$
V(W) - \bigl(G^\top \Omega^{-1} G\bigr)^{-1} \succeq 0
$$

in the Loewner positive-semidefinite order, with equality at $W^* = c\,\Omega^{-1}$ for every scalar $c > 0$. In particular, any feasible two-step GMM estimator with $\hat{W}_n = \hat{\Omega}_n^{-1} \xrightarrow{p} \Omega^{-1}$ achieves asymptotic covariance $(G^\top \Omega^{-1} G)^{-1}$.

**Proof sketch.** Set $A = (G^\top W G)^{-1} G^\top W \Omega^{1/2}$ and $B = \Omega^{-1/2} G$. Then $A B = I_k$, $V(W) = A A^\top$, and $(G^\top \Omega^{-1} G)^{-1} = (B^\top B)^{-1}$. Defining $C = A - (B^\top B)^{-1} B^\top$, we have $C B = 0$, hence

$$
A A^\top - (B^\top B)^{-1} = C C^\top \succeq 0,
$$

with equality whenever $W = c\,\Omega^{-1}$ ($c > 0$).

## Depends on

- [Asymptotic normality of the generalized method of moments estimator](gmm-asymptotic-normality.md)

## Proof depends on

- [Asymptotic normality of the generalized method of moments estimator](gmm-asymptotic-normality.md)

## Sources

- Lars Peter Hansen, "Large Sample Properties of Generalized Method of Moments Estimators", *Econometrica* 50(4):1029–1054, 1982, [doi:10.2307/1912775](https://doi.org/10.2307/1912775), Theorem 3.2 (pp. 1043–1045).
- Whitney K. Newey and Daniel McFadden, "Chapter 36: Large sample estimation and hypothesis testing", *Handbook of Econometrics*, Vol. 4, Elsevier, 1994, pp. 2111–2245, [doi:10.1016/S1573-4412(05)80005-4](https://doi.org/10.1016/S1573-4412(05)80005-4), Section 5.1 (pp. 2164–2166).

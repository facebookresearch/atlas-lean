# Newey convergence rates and normality for series estimators

Least-squares series estimators of a regression function achieve mean-square and uniform convergence rates governed by the number of terms, the sup-norm size of the basis and the approximation error, and smooth functionals are asymptotically normal.

**Setting.** Let $(y_i,x_i)$ be i.i.d., $x\in\mathcal{X}\subset\mathbb{R}^r$, $g_0(x)=E[y\mid x]$ with $\operatorname{Var}(y\mid x)$ bounded. For $K=K_n$ let $p^K(x)=(p_{1K}(x),\dots,p_{KK}(x))^\top$, $\hat g(x)=p^K(x)^\top\hat\beta$, $\hat\beta=(P^\top P)^{-}P^\top Y$. Assume for each $K$ there is nonsingular $B$ such that $P^K=Bp^K$ has $E[P^K(x)P^K(x)^\top]$ with smallest eigenvalue bounded away from zero, with

$$
\zeta_0(K)=\sup_{x\in\mathcal{X}}\lVert P^K(x)\rVert,\qquad \zeta_0(K)^2K/n\to 0,
$$

and that there are $\alpha>0$ and $\beta_K$ with $\sup_x\lvert g_0(x)-p^K(x)^\top\beta_K\rvert=O(K^{-\alpha})$.

**Theorem (Newey 1997).** Then

$$
\int(\hat g-g_0)^2\,dF_0=O_p(K/n+K^{-2\alpha}),\qquad \sup_x\lvert\hat g(x)-g_0(x)\rvert=O_p\big(\zeta_0(K)(\sqrt{K/n}+K^{-\alpha})\big),
$$

and under further conditions, including $\sqrt{n}K^{-\alpha}\to 0$, suitably normalized linear functionals of $\hat g$ are asymptotically normal with consistently estimable variance. For power series $\zeta_0(K)=O(K)$ and for regression splines $\zeta_0(K)=O(K^{1/2})$ on suitable designs.

## Depends on

None.

## Proof depends on

None.

## Expansion

- Show the normalized sample second-moment matrix converges to its expectation in operator norm when $\zeta_0(K)^2K/n\to 0$.
- Bound the variance part by $K/n$ and the bias part by the approximation error.
- Convert to sup norm by Cauchy-Schwarz with $\zeta_0(K)$, and derive normality of functionals by a triangular-array central limit theorem.

## Sources

- W. K. Newey (1997), Convergence rates and asymptotic normality for series estimators, Journal of Econometrics 79(1), 147-168.
- Related earlier working-paper record: W. K. Newey (1991), [Consistency and asymptotic normality of nonparametric projection estimators](http://hdl.handle.net/1721.1/63371), MIT working paper.

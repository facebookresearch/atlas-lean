# Uniform stability implies high-probability generalization

Let $A$ be an algorithm defined on samples of every size $m - 1$ and $m$ (with $A$ on the empty sample defined when
$m = 1$). It has uniform stability $\beta$ with respect to a loss $\ell$ if for every sample $S$ of size $m$, every $i$ and
every $z$, $\lvert \ell(A_S, z) - \ell(A_{S \setminus i}, z) \rvert \le \beta$, where $S \setminus i$ removes the $i$-th point.
Assume this deletion-stability condition. For each training size $k\in\{m-1,m\}$, suppose $(T,z)\mapsto\ell(A_T,z)$ is jointly measurable and takes values in $[0,M]$. For $S=(z_1,\ldots,z_m)\sim D^m$ and $0<\delta<1$, put $t=(4m\beta+M)\sqrt{\ln(1/\delta)/(2m)}$. Then $\Pr[R(A_S)\le R_{\mathrm{emp}}(A_S)+2\beta+t]\ge 1-\delta$ and, separately, $\Pr[R(A_S)\le R_{\mathrm{loo}}(S)+\beta+t]\ge 1-\delta$, where $R_{\mathrm{loo}}(S)=m^{-1}\sum_{i=1}^{m}\ell(A_{S\setminus i},z_i)$.

## Expansion

Statement prerequisites:

- [Expected risk](../risk.md)
- [Empirical risk](../empirical-risk.md)

## Related topics

- [Uniform stability implies generalization in expectation](abs-integral-empirical-risk-sub-risk-le.md)

## Sources

- Stability and Generalization (Bousquet & Elisseeff, JMLR 2, 2002), Theorem 12, eqs. (11)-(12). <https://www.jmlr.org/papers/volume2/bousquet02a/bousquet02a.pdf>

# Stock-Yogo weak-instrument bias and size bounds

Under weak-instrument asymptotics, the worst-case relative bias of two-stage least squares and the worst-case size of its Wald test are decreasing functions of the smallest eigenvalue of the concentration matrix, which the Cragg–Donald statistic bounds; this yields tests of the hypothesis that instruments are weak.

**Setting.** Consider $y=Y\beta+X\gamma+u$ and $Y=Z\Pi+X\Phi+V$ with $Y\in\mathbb R^{n\times m}$ endogenous and $L$ excluded instruments, $L\ge m+2$ for the bias criterion. Let $Z^\perp=M_XZ$, $Y^\perp=M_XY$, $\hat\Sigma_{VV}=Y'M_{\bar Z}Y/(n-r-L)$ with $\bar Z=[X,Z]$ and $r$ columns in $X$. Errors are homoskedastic with $\Sigma_{VV}$ positive definite. Weak-instrument asymptotics set $\Pi=C/\sqrt n$, so the concentration matrix $\Lambda_n=\Sigma_{VV}^{-1/2}\Pi'Z^{\perp\prime}Z^\perp\Pi\Sigma_{VV}^{-1/2}$ converges. The Cragg–Donald statistic $g_{\min}$ is the smallest eigenvalue of

$$
G_n=\hat\Sigma_{VV}^{-1/2}Y^{\perp\prime}P_{Z^\perp}Y^\perp\hat\Sigma_{VV}^{-1/2}/L,
$$

which equals the first-stage $F$ statistic when $m=1$.

**Theorem (Stock and Yogo 2005).** Under weak-instrument asymptotics:

- The bias of 2SLS relative to the inconsistency of OLS, maximized over the direction of endogeneity, has a limit that is a decreasing function of $\mu_{\min}^2$, the smallest eigenvalue of $\lim\Lambda_n/L$, given $(m,L)$.
- The rejection probability of the nominal level-$\alpha$ 2SLS Wald test, maximized over the direction of endogeneity, has a limit that is a decreasing function of $\mu_{\min}^2$; the same holds for LIML and Fuller k-class estimators.
- $L\,g_{\min}$ converges in distribution to the smallest eigenvalue of a noncentral Wishart matrix with $L$ degrees of freedom and noncentrality $\lim\Lambda_n$; for $m=1$ the limit is noncentral $\chi^2_L$ with noncentrality $L\mu_{\min}^2$.

Consequently, rejecting the null of weak instruments (worst-case relative bias above $b$, or worst-case size above $r$) when $g_{\min}$ exceeds the corresponding critical value has asymptotic size at most the nominal level.

## Expansion

- Derive weak-instrument limits of the k-class estimators and Wald statistics as functions of Gaussian matrices and the concentration matrix.
- Maximize the limiting relative bias and size over the endogeneity direction and show monotonicity in $\mu_{\min}^2$.
- Obtain the noncentral Wishart limit of $L\,G_n$ and a stochastic lower bound for its smallest eigenvalue.
- Invert these bounds to obtain conservative critical values for $g_{\min}$.

## Depends on

- [k-class, LIML and Fuller estimators](k-class-and-liml-estimators.md)

## Proof depends on

None.

## Sources

- J. H. Stock, M. Yogo (2005). [Testing for Weak Instruments in Linear IV Regression](https://doi.org/10.1017/cbo9780511614491.006). *Identification and Inference for Econometric Models*, 80-108.

# Martingale problem under an exponential tilt

Let $E\subseteq\mathbb R$ be a compact interval (for example $[0,1]$) and $Lf=\tfrac a2f''+bf'$ with $a\ge0$ and $b$ bounded measurable on $E$, $a$ bounded, on $\mathcal D(L)=C^2(E)$. Let $X$ solve the [martingale problem](martingale-problems-generic-definition.md) for $L$ with respect to $(\mathcal F_t)$ on $(\Omega,\mathcal F,\mathbb P)$, with continuous paths. Let $g\in C^2(E)$ with $g\ge c>0$, and let

$$Z_t=\frac{g(X_t)}{g(X_0)}\exp\Bigl(-\int_0^t\frac{Lg}{g}(X_s)\,ds\Bigr),$$

an $(\mathcal F_t)$-martingale by the [exponential martingale lemma](exponential-martingale-for-positive-test-functio.md). Fix $t_0>0$ and define $\mathbb Q$ on $\mathcal F_{t_0}$ by $d\mathbb Q=Z_{t_0}\,d\mathbb P$. Then under $\mathbb Q$ the process $(X_t)_{t\le t_0}$ solves the martingale problem on $[0,t_0]$ for

$$L^gf=Lf+a\,\frac{g'}g\,f',\qquad f\in C^2(E),$$

with the same initial law. The same holds on a simplex for $Lf=\tfrac12\sum_{i,j}a_{ij}\partial_i\partial_jf+\sum_ib_i\partial_if$, with $L^gf=Lf+\sum_{i,j}a_{ij}\frac{\partial_ig}g\,\partial_jf$, where in both formulas $(a_{ij})$ is the symmetric representative of the second-order coefficient matrix.

Examples on $E=[0,1]$ with $a(x)=x(1-x)$: for $g(x)=e^{\alpha x}$, $L^g$ has drift $b(x)+\alpha x(1-x)$. So tilting the neutral Wright–Fisher generator ($b=0$) gives genic selection with coefficient $\alpha$, and tilting a Wright–Fisher generator with mutation drift $b$ adds the same selection term to it. Tilting $L^g$ by $1/g$ returns $L$.

## Depends on

- [Exponential martingale of a positive test function in a martingale problem](exponential-martingale-for-positive-test-functio.md)
- [Product rule for martingale-problem martingales and continuous finite-variation factors](product-rule-for-mp-martingales-and-continuous-f.md)
- [Martingale problems](martingale-problems-generic-definition.md)

## Proof depends on

- [General optional stopping for uniformly integrable martingales](../../martingales/optional-stopping-theorem/integral-stopped-value-at-top-eq-of-unif.md)

## Expansion

A full proof page must establish:

**Use the product rule under $\mathbb P$.** The interval identity is $L(fg)=g\,Lf+f\,Lg+a\,f'g'$, so $L(fg)-f\,Lg=gL^gf$. Write $k=Lg/g$ and $V_t=\exp(-\int_0^t k(X_r)\,dr)$. On $[0,t_0]$, $k$ is bounded and $Z_t=g(X_t)V_t/g(X_0)$ is positive and bounded. By the linked exponential martingale lemma, $Z_0=1$ and $\mathbb E_{\mathbb P}Z_t=1$, so the terminal density defines a probability measure. The linked product rule for $fg$ and $k$ gives the compensated product with drift $V_r(L(fg)-kfg)(X_r)$. Dividing by $g(X_0)$, which is $\mathcal F_0$-measurable and bounded away from zero, preserves the martingale property. The resulting $\mathbb P$-martingale is

$$
f(X_t)Z_t-f(X_0)-\int_0^t Z_r L^gf(X_r)\,dr.
$$

**Test increments under $\mathbb Q$.** Fix $0\le s\le t\le t_0$ and $B\in\mathcal F_s$. For each $r\in[s,t]$, $\mathbb E_{\mathbb P}[Z_{t_0}\mid\mathcal F_r]=Z_r$ and $\mathbf 1_BL^gf(X_r)$ is $\mathcal F_r$-measurable. Joint measurability of the adapted continuous process on the fixed time interval, followed by composition with the bounded measurable $L^gf$, gives a jointly measurable integrand; boundedness justifies Fubini. Hence

$$
\mathbb E_{\mathbb Q}\Bigl[\mathbf 1_B\int_s^t L^gf(X_r)\,dr\Bigr]
=\mathbb E_{\mathbb P}\Bigl[\mathbf 1_B\int_s^t Z_r L^gf(X_r)\,dr\Bigr].
$$

In $\mathbb E_{\mathbb Q}[\mathbf 1_Bf(X_t)]$ and $\mathbb E_{\mathbb Q}[\mathbf 1_Bf(X_s)]$, conditioning similarly replaces the terminal density by $Z_t$ and $Z_s$, respectively. The preceding $\mathbb P$-martingale identity then gives zero expectation for the compensated increment tested against $\mathbf 1_B$ under $\mathbb Q$. This proves the $\mathbb Q$-martingale on the same filtration. Also $\mathbb E_{\mathbb P}[Z_{t_0}\mid\mathcal F_0]=1$, so the law of $X_0$ is unchanged.

**Check the coefficient convention.** On the simplex the second-order term uses only the symmetric part of the matrix, since its antisymmetric part contracts to zero against the symmetric Hessian. In the product rule the two mixed-derivative terms then combine to $\sum_{i,j}a_{ij}\,\partial_i g\,\partial_j f$ with that symmetric representative. The inverse tilt cancels the additional first-order term because the derivative of $1/g$ divided by $1/g$ is the negative of the derivative of $g$ divided by $g$.

- The examples and the inverse tilt.

## Sources

- S. N. Ethier and T. G. Kurtz, *Markov Processes: Characterization and Convergence*, Wiley (1986), <https://doi.org/10.1002/9780470316658>, Ch. 4, Sec. 3 (exponential martingales and change of measure for martingale problems).

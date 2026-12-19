# Samworth's optimal weighted nearest neighbour classifiers

An asymptotic expansion of the regret of weighted nearest neighbour classifiers identifies, when the bias constant is positive, weights that are asymptotically optimal within a class $W_{n,\beta}$ of weight vectors, which improve on unweighted k-NN within the same class by a factor depending only on the dimension.

**Theorem (Samworth).** Let $(X,Y),(X_1,Y_1),\dots,(X_n,Y_n)$ be independent and identically distributed, the first pair being the test pair and the others the training sample, with $X\mid Y=r\sim P_r$ on $\mathbb R^d$ ($r=1,2$) and prior $\pi_1=\mathbb P(Y=1)\in(0,1)$. Suppose that [Samworth's regularity conditions](samworth-nearest-neighbour-regularity-conditions.md) hold for a classification region $\mathcal R$, with Bayes boundary $\mathcal S=\{x\in\mathcal R:\eta(x)=1/2\}$, and measure a classifier $C$ by its restricted risk $R_{\mathcal R}(C)=\mathbb P(C(X)\ne Y,\ X\in\mathcal R)$. For weights $w_n=(w_{n1},\dots,w_{nn})$ with $w_{ni}\ge0$ and $\sum_iw_{ni}=1$, the weighted nearest neighbour classifier assigns $x$ to class $1$ iff $\sum_iw_{ni}\mathbf 1\{Y_{(i)}=1\}\ge1/2$, where $Y_{(i)}$ is the label of the $i$-th nearest neighbour of $x$. For $0<\beta<1/2$ let $W_{n,\beta}$ be the set of such weight vectors with, writing $\alpha_i=i^{1+2/d}-(i-1)^{1+2/d}$ and $k_2=\lfloor n^{1-\beta}\rfloor$:
(i) $\sum_iw_{ni}^2\le n^{-\beta}$; (ii) $n^{-4/d}(\sum_i\alpha_iw_{ni})^2\le n^{-\beta}$; (iii) $n^{2/d}\sum_{i>k_2}w_{ni}/\sum_i\alpha_iw_{ni}\le1/\log n$; (iv) $\sum_{i>k_2}w_{ni}^2/\sum_iw_{ni}^2\le1/\log n$; (v) $\sum_iw_{ni}^3/(\sum_iw_{ni}^2)^{3/2}\le1/\log n$. Let $B_1>0$ and $B_2\ge0$ be the [boundary-integral constants](samworth-boundary-integral-regret-constants.md), which depend only on the distribution, the region and the norm. If $B_2>0$ (the source's nondegeneracy condition; $B_2$ can vanish, e.g. for symmetric Gaussian location classes in $d=1$), then, uniformly over $W_{n,\beta}$,

$$
R_{\mathcal R}(\hat C_n^{w})-R_{\mathcal R}(C^{\mathrm{Bayes}})=\Big(B_1\sum_{i=1}^nw_{ni}^2+B_2\Big(\sum_{i=1}^n\frac{\alpha_iw_{ni}}{n^{2/d}}\Big)^2\Big)\{1+o(1)\}.
$$

If moreover $\beta<\min(d,4)/(d+4)$ is fixed, then weights that are asymptotically optimal within $W_{n,\beta}$ are, with $k^*=\Big\lfloor\Big(\frac{d(d+4)}{2(d+2)}\cdot\frac{B_1}{B_2}\Big)^{d/(d+4)}n^{4/(d+4)}\Big\rfloor$,

$$
w_{ni}^*=\frac{1}{k^*}\Big[1+\frac d2-\frac{d}{2k^{*2/d}}\alpha_i\Big]\ \ (1\le i\le k^*),\qquad w_{ni}^*=0\ \ (i>k^*),
$$

and the ratio of the optimal weighted regret to the optimal unweighted $k$-NN regret, both optima taken within $W_{n,\beta}$, converges to a constant in $(0,1)$ depending only on $d$. Nothing is claimed about weights, or numbers $k$ of neighbours, outside $W_{n,\beta}$. The relative error does not hold in general when $B_2=0$: with $X$ uniform on $[-1,1]$, $\eta(x)=1/2+x/8+x^4/16$, $\beta=0.05$ and $k\asymp n^{0.9}$ equal weights, $B_2=0$ but the regret is of order at least $n^{-0.8}$, not $n^{-0.9}$.

## Expansion


Samworth's Theorem 1 is stated, as above, for the restricted risk and for fixed $\beta\in(0,1/2)$ (Section 2, pp. 2737–2738 and 2740–2741). The linked pages give the regularity conditions, the linear margin bound, the local vote-bias coefficient, and the boundary integrals defining $B_1$ and $B_2$. The remaining steps are to control regret away from the boundary, justify the local Taylor and normal approximations uniformly under the five weight conditions, and integrate across the boundary to obtain the regret expansion. For $B_2>0$ and fixed $0<\beta<\min(d,4)/(d+4)$, it remains to justify minimization of the leading regret over the weights in $W_{n,\beta}$ and derive the comparison with unweighted $k$-NN optimally tuned within the same class (Theorem 2 and Corollary 3, p. 2742).

## Depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Samworth's regularity conditions for nearest neighbour regret](samworth-nearest-neighbour-regularity-conditions.md)
- [Samworth's boundary-integral regret constants](samworth-boundary-integral-regret-constants.md)

## Proof depends on

- [Bayes optimality, kernel version](../../pac-learning/bayes-optimal-predictor/error-binary-bayes-classifier-le.md)
- [Samworth's linear margin bound](samworth-linear-margin-bound.md)
- [Samworth's local vote-bias coefficient](samworth-local-vote-bias-coefficient.md)

## Sources

- R. J. Samworth, *Optimal weighted nearest neighbour classifiers*, Annals of Statistics 40(5) (2012), main asymptotic expansion and optimal-weights theorems (Sections 2–3). <https://doi.org/10.1214/12-AOS1049>

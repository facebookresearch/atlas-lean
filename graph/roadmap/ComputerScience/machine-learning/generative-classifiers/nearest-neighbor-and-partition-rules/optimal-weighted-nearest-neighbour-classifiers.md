# Samworth's optimal weighted nearest neighbour classifiers

An asymptotic expansion of the regret of weighted nearest neighbour classifiers identifies the optimal weights, which, when the bias constant is positive, improve on unweighted k-NN by a factor depending only on the dimension.

**Theorem (Samworth).** Let $X\mid Y=r\sim P_r$ on $\mathbb R^d$ ($r=1,2$) with prior $\pi_1=\mathbb P(Y=1)\in(0,1)$, and suppose the class densities satisfy the source's smoothness and tail conditions near the Bayes boundary $\mathcal S=\{x:\eta(x)=1/2\}$, a compact $(d-1)$-manifold on which $\nabla\eta\ne0$. For weights $w_n=(w_{n1},\dots,w_{nn})$ with $w_{ni}\ge0$ and $\sum_iw_{ni}=1$, the weighted nearest neighbour classifier assigns $x$ to class $1$ iff $\sum_iw_{ni}\mathbf 1\{Y_{(i)}=1\}\ge1/2$, where $Y_{(i)}$ is the label of the $i$-th nearest neighbour of $x$. For $\beta>0$ let $W_{n,\beta}$ be the set of such weight vectors with, writing $\alpha_i=i^{1+2/d}-(i-1)^{1+2/d}$ and $k_2=\lfloor n^{1-\beta}\rfloor$:
(i) $\sum_iw_{ni}^2\le n^{-\beta}$; (ii) $n^{-4/d}(\sum_i\alpha_iw_{ni})^2\le n^{-\beta}$; (iii) $n^{2/d}\sum_{i>k_2}w_{ni}/\sum_i\alpha_iw_{ni}\le1/\log n$; (iv) $\sum_{i>k_2}w_{ni}^2/\sum_iw_{ni}^2\le1/\log n$; (v) $\sum_iw_{ni}^3/(\sum_iw_{ni}^2)^{3/2}\le1/\log n$. Then, uniformly over $W_{n,\beta}$,

$$
R(\hat C_n^{w})-R(C^{\mathrm{Bayes}})=\Big(B_1\sum_{i=1}^nw_{ni}^2+B_2\Big(\sum_{i=1}^n\frac{\alpha_iw_{ni}}{n^{2/d}}\Big)^2\Big)\{1+o(1)\},
$$

with constants $B_1>0$ and $B_2\ge0$ depending only on the distribution. If moreover $B_2>0$ (the source's nondegeneracy condition; $B_2$ can vanish, e.g. for symmetric Gaussian location classes in $d=1$), the minimizing weights are, with $k^*\asymp n^{4/(d+4)}$ (explicit constant in the source),

$$
w_{ni}^*=\frac{1}{k^*}\Big[1+\frac d2-\frac{d}{2k^{*2/d}}\alpha_i\Big]\ \ (1\le i\le k^*),\qquad w_{ni}^*=0\ \ (i>k^*),
$$

and the ratio of the optimal weighted regret to the optimal unweighted $k$-NN regret converges to a constant in $(0,1)$ depending only on $d$.

## Expansion


Samworth's Theorem 1 is stated for the restricted risk $R_{\mathcal R}(C)=\mathbb P(C(X)\ne Y,\ X\in\mathcal R)$ and for fixed $\beta\in(0,1/2)$ (Section 2, pp. 2737–2738 and 2740–2741). The linked pages give the regularity conditions, the linear margin bound, the local vote-bias coefficient, and the boundary integrals defining $B_1$ and $B_2$. The remaining steps are to control regret away from the boundary, justify the local Taylor and normal approximations uniformly under the five weight conditions, and integrate across the boundary to obtain the regret expansion. For $B_2>0$, it remains to justify minimization of the leading regret over nonnegative normalized weights and derive the comparison with optimally tuned unweighted $k$-NN (Theorem 2 and Corollary 3, p. 2742).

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

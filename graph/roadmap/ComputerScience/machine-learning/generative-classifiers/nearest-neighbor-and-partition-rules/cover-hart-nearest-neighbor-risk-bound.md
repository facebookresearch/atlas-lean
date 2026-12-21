# Cover-Hart asymptotic risk bound for the nearest neighbor rule

In a separable metric space the asymptotic risk of the nearest neighbor rule lies between the Bayes risk and $R^*(2-MR^*/(M-1))$ for $M$ classes, at most twice the Bayes risk.

**Theorem (Cover–Hart).** Let $(\mathcal X,\rho)$ be a separable metric space, let $(X,Y)$ take values in $\mathcal X\times\{1,\dots,M\}$ with $M\ge2$, and let $(X_1,Y_1),(X_2,Y_2),\dots$ be i.i.d. copies independent of $(X,Y)$. Let $Y_n'$ be the label of the nearest neighbor of $X$ among $X_1,\dots,X_n$ (ties broken by smallest index), and $R_n=\mathbb P(Y_n'\ne Y)$. Assume the posteriors $x\mapsto\mathbb P(Y=k\mid X=x)$ are continuous almost everywhere with respect to $P_X$ (or more generally that Lebesgue points exist $P_X$-a.e.). Then $R=\lim_nR_n$ exists and

$$
R^*\le R\le R^*\Big(2-\frac{M}{M-1}R^*\Big),
$$

where $R^*$ is the Bayes risk. For $M=2$ this reads $R\le2R^*(1-R^*)$. Both bounds are attained by suitable distributions.

## Expansion

Show that the nearest neighbor $X_{(1)}$ of $X$ converges to $X$ almost surely in a separable space, so the neighbor's posterior converges to that of $X$. Express the limiting conditional risk as $1-\sum_k p_k(x)^2$ and bound it pointwise using $\sum_{k\ne k^*}p_k^2\ge(1-p_{k^*})^2/(M-1)$. Integrate and apply the Cauchy–Schwarz (Jensen) inequality to get the upper bound in terms of $R^*$; the lower bound is Bayes optimality.

## Depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Finite-sample bound for the 1-nearest-neighbor rule](../../pac-learning/finite-sample-bound-for-the-1-nearest-neighbor-rule.md)

## Proof depends on

- [One Nearest Neighbor](../../pac-learning/1-nearest-neighbor-rule/one-nearest-neighbor.md)
- [Finite-sample bound for the 1-nearest-neighbor rule](../../pac-learning/finite-sample-bound-for-the-1-nearest-neighbor-rule.md)

## Sources

- T. M. Cover and P. E. Hart, *Nearest neighbor pattern classification*, IEEE Transactions on Information Theory 13(1) (1967), main theorem. <https://doi.org/10.1109/TIT.1967.1053964>
- L. Devroye, L. Györfi and G. Lugosi, *A Probabilistic Theory of Pattern Recognition*, Springer, Stochastic Modelling and Applied Probability 31 (1996), Chapter 5. <https://doi.org/10.1007/978-1-4612-0711-5>

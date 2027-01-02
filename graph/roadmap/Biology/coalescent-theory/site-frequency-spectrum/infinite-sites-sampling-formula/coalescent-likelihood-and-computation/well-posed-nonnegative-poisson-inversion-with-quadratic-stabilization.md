# Well-posed nonnegative Poisson inversion with quadratic stabilization

Let $A$ be a nonnegative real $k\times n$ matrix, $b\in(0,\infty)^k$, $N\in[0,\infty)^k$, and $D$ a fixed real matrix with $n$ columns. For $x\in[0,\infty)^n$ write $y(x)=Ax+b$ and define

$$
F_N(x)=\sum_{i=1}^k\bigl(y_i(x)-N_i\log y_i(x)\bigr)+\|Dx\|^2,
\qquad
\Phi_{N,\lambda}(x)=F_N(x)+\frac{\lambda}{2}\|x\|^2.
$$

Use Euclidean norms. For every $\lambda>0$, the objective $\Phi_{N,\lambda}$ is $\lambda$-strongly convex on the nonnegative orthant and has exactly one minimizer there, denoted by $\hat x_\lambda(N)$. No rank assumption is needed. The matrix $D$ can be zero or take differences of neighboring weights. Zero columns of $A$ and all-zero counts are allowed. With no bins the sum is empty and the minimizer is zero. With no unknowns the feasible set is a singleton.

For integer counts, the sum is the negative log-likelihood of independent Poisson counts with means $y_i(x)$, up to a constant independent of $x$. In the model of blocks identical by descent, a probability vector $x$ gives the weights of the law $\mu$ on $n$ fixed ancestry times. Then $Ax$ gives expected detected true counts in the length bins, and $b_i$ is the expected number of false reports in bin $i$, assumed positive here. The optimization imposes only nonnegativity, not a sum constraint.

## Depends on

- [Observed IBD block lengths with missed blocks and length errors](observed-ibd-block-lengths-with-missed-blocks-and-length-errors.md)
- [Poisson log-likelihood of counts](../../../../../Probability/statistical-estimation/likelihood-fisher-information-and-efficiency/likelihood-and-maximum-likelihood-estimators/poisson-log-lik.md): the criterion extends the count-dependent terms to nonnegative real data.

## Proof depends on

- [The logarithm of a positive affine function is concave](../../../../../Analysis/convex-analysis-and-variations/convex-functions/operations-preserving-convexity/concave-on-log-affine.md): restrict each $y_i$ to a line segment in the orthant, where it is at least $b_i$. The term with $N_i=0$ is affine.
- [Strong convexity of half the squared distance](../../../../../Analysis/convex-analysis-and-variations/convex-functions/uniformly-and-strongly-convex-functions/strong-convex-on-half-sq-dist.md): take the center to be zero. Composition with $D$ preserves convexity, but the difference penalty can have flat directions.
- [Adding a convex function preserves strong convexity](../../../../../Analysis/convex-analysis-and-variations/convex-functions/uniformly-and-strongly-convex-functions/strong-convex-on-add-convex-on.md): the ridge supplies the modulus $\lambda$.
- [Minimum attainment for uniformly convex functions](../../../../../Analysis/convex-analysis-and-variations/convex-functions/exists-is-min-on.md): the orthant is nonempty and closed, and the objective is continuous there.

## Sources

The result is derived here.

# Bregman divergences are exactly the losses minimized by the conditional mean

Among smooth losses vanishing on the diagonal, exactly the Bregman divergences make the mean the unique minimizer of expected loss for every distribution.

**Theorem (Banerjee–Guo–Wang).** Let $S\subseteq\mathbb R^d$ be convex with nonempty interior and let $F:S\times\operatorname{int}S\to[0,\infty)$ be continuous with continuous second partial derivatives in its second argument, with $F(x,x)=0$ for all $x\in\operatorname{int}S$. Then the following are equivalent:

1. for every random variable $X$ with values in $S$ and $\mathbb E X\in\operatorname{int}S$ (and $\mathbb E\,F(X,y)<\infty$ for all $y$), the expectation $\mathbb E X$ is the unique minimizer of $y\mapsto\mathbb E\,F(X,y)$;
2. there is a strictly convex differentiable $\phi:S\to\mathbb R$ such that $F(x,y)=D_\phi(x,y)=\phi(x)-\phi(y)-\langle\nabla\phi(y),x-y\rangle$.

Consequently the conditional expectation $\mathbb E[X\mid\mathcal G]$ is the optimal $\mathcal G$-measurable predictor of $X$ under $F$ iff $F$ is a Bregman divergence.

## Expansion

For $2\Rightarrow1$, expand $\mathbb E D_\phi(X,y)-\mathbb E D_\phi(X,\mathbb EX)=D_\phi(\mathbb EX,y)\ge0$ with equality iff $y=\mathbb EX$ by strict convexity. For $1\Rightarrow2$, apply the optimality to two-point distributions and differentiate in the mixing weight and the support points, obtaining a PDE that forces $\partial_y F(x,y)$ to be linear in $x$ with a Hessian kernel, then integrate to get the Bregman form. The conditional statement follows by applying the result to regular conditional distributions.

## Depends on

- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Proof depends on

- [Bregman divergence (prox-function) of a distance-generating function](../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/mirror-descent/bregman.md)

## Sources

- A. Banerjee, X. Guo and H. Wang, *On the optimality of conditional expectation as a Bregman predictor*, IEEE Transactions on Information Theory 51(7) (2005), main theorems (Sections II–III). <https://doi.org/10.1109/TIT.2005.850145>

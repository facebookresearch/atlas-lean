# The second boundary value problem for the dual pressure

Let $D,\Omega\subset\mathbb R^3$ be nonempty bounded open convex sets, with $|\Omega|=1$. Let $\rho\,dX$ be a probability measure concentrated on $D$ with a density satisfying, for every compact $K\subset D$,

$$
0<\lambda_K\le\rho(X)\le\Lambda_K<\infty\qquad (X\in K)
$$

for some constants $\lambda_K,\Lambda_K$. No uniform lower bound as $X$ approaches $\partial D$ is assumed.

There is a convex $Q:D\to\mathbb R$, unique up to an additive constant, satisfying the transport boundary condition

$$
(\nabla Q)_\#(\rho\,dX)=\mathcal L^3|_\Omega.
$$

The gradient is the unique quadratic optimal transport map up to $\rho\,dX$-null sets. The potential $Q$ is strictly convex and satisfies $\det D^2Q=\rho$ in the Alexandrov sense on $D$: for every Borel $E\subset D$,

$$
\mathcal L^3\!\left(\bigcup_{X\in E}\partial Q(X)\right)=\int_E\rho(X)\,dX,
$$

where $\partial Q(X)$ consists of the vectors $a$ with $Q(Y)\ge Q(X)+a\cdot(Y-X)$ for every $Y\in D$.

## Depends on

- [Monge transport maps and costs](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-optimal-transport-problem.md)
- [Convex subdifferential](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)

## Proof depends on

- [Brenier's theorem](../../../MeasureTheory/optimal-transport/brenier-s-theorem/brenier.md)
- [Monge–Ampère equation for a Brenier potential](../../../MeasureTheory/optimal-transport/geometric-and-dynamic-optimal-transport/monge-ampere-equation-for-brenier-potential.md)

## Expansion

The additional regularity input to isolate is the passage from transport to the Alexandrov measure identity and strict convexity with only local bounds on the source density.

## Sources

- L. Ambrosio, M. Colombo, G. De Philippis and A. Figalli, [*A global existence result for the semigeostrophic equations in three dimensional convex domains*](https://arxiv.org/abs/1205.5435v2), Discrete Contin. Dyn. Syst. 34 (2014), 1251–1268, authors' version arXiv:1205.5435v2, §2, Theorem 2.1(i), p. 4, with bounded convex source $D$ and unit target density on $\Omega$.

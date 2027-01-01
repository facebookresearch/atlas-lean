# Echenique comparative statics by adaptive dynamics

When equilibria are rest points of a monotone adjustment process, the equilibrium reached by the process from an old equilibrium after an upward shock lies above the old one. This is an order-theoretic version of the correspondence principle that needs no differentiability.

**Setting.** Let $X\subseteq\mathbb{R}^n$ be compact with the componentwise order, $T$ a poset, and $g:X\times T\to X$ such that $g(\cdot,t)$ is continuous and monotone ($x\le y$ implies $g(x,t)\le g(y,t)$) and $g(x,t'')\ge g(x,t')$ for $t''\ge t'$. Equilibria are fixed points. Let $x'=g(x',t')$, $t''\ge t'$, and define the adjustment path $x_0=x'$, $x_{k+1}=g(x_k,t'')$.

**Theorem (Echenique 2002).** The path $(x_k)$ is nondecreasing and converges to a fixed point $x''$ of $g(\cdot,t'')$ with

$$
x''\ge x',
$$

and $x''$ is the least fixed point of $g(\cdot,t'')$ in $\{x\in X: x\ge x'\}$.

## Expansion

- $x_1=g(x',t'')\ge g(x',t')=x'$, and monotonicity of $g(\cdot,t'')$ propagates $x_{k+1}\ge x_k$ by induction.
- A nondecreasing sequence in a compact subset of $\mathbb{R}^n$ converges componentwise to a point of $X$; continuity makes the limit a fixed point.
- If $y=g(y,t'')$ with $y\ge x'$, induction gives $x_k\le y$, so $x''\le y$.

## Depends on

- [Samuelson correspondence principle](samuelson-correspondence-principle.md)
- [Milgrom-Roberts comparing equilibria theorem](milgrom-roberts-comparing-equilibria.md)

## Proof depends on

None.

## Sources

- [Echenique (2002), Comparative Statics by Adaptive Dynamics and the Correspondence Principle, Econometrica 70, 833–844](https://doi.org/10.1111/1468-0262.00308)

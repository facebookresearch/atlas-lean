# Antonelli integrability theorem for inverse demand

A smooth income-normalized inverse demand system that is the normalized gradient of a quasiconcave utility has a symmetric, negative semidefinite Antonelli matrix. Conversely, symmetry together with strict negativity on the budget hyperplane makes it locally the normalized gradient of a strictly quasiconcave utility: symmetry gives an integrating factor and strict negativity gives convex preferences.

**Setting.** Fix $n\ge2$, a nonempty open set $X\subseteq\mathbb{R}^n_{++}$ and a $C^2$ inverse demand $P:X\to\mathbb{R}^n_{++}$ with $P(x)\cdot x=1$, with Antonelli matrix $A(x)$. A $C^2$ function $u$ on an open set $V\subseteq X$ *generates* $P$ on $V$ if $x\cdot\nabla u(x)>0$ and

$$
P(x)=\frac{\nabla u(x)}{x\cdot\nabla u(x)}\qquad(x\in V).
$$

**Theorem (Antonelli 1886; Hurwicz 1971).**

1. If $u$ is quasiconcave on an open convex set $V$ and generates $P$ there, then $A(x)$ is symmetric and $v^{\top}A(x)v\le0$ for all $x\in V$ and $v\in\mathbb{R}^n$.
2. If $A(x)$ is symmetric for all $x\in X$ and $v^{\top}A(x)v<0$ whenever $v\ne0$ and $P(x)\cdot v=0$, then every $x^0\in X$ has an open convex neighborhood $V$ and a strictly quasiconcave $C^2$ function $u$ on $V$ that generates $P$ on $V$.

Since $A(x)x=0$ and $A(x)$ is symmetric, writing $v=w+(P(x)\cdot v)\,x$ with $P(x)\cdot w=0$ gives $v^{\top}A(x)v=w^{\top}A(x)w$, so negativity need only be checked on the budget hyperplane.

## Depends on

- [Inverse demand and the Antonelli matrix](antonelli-matrix-inverse-demand.md)
- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Inverse demand and the Antonelli matrix](antonelli-matrix-inverse-demand.md)

## Expansion

- Necessity: substitute $P=\nabla u/(x\cdot\nabla u)$ and compute $A=(x\cdot\nabla u)^{-1}(I-Px^{\top})\nabla^2u\,(I-xP^{\top})$; quasiconcavity makes $\nabla^2u$ negative semidefinite on the hyperplane orthogonal to $\nabla u$, which is the range of $I-xP^{\top}$.
- Show that symmetry of $A$ is equivalent to the Frobenius condition $\omega\wedge d\omega=0$ for the Pfaffian form $\omega=\sum_iP_i\,dx_i$.
- Apply the Frobenius theorem to get, near $x^0$, $u$ and $\lambda>0$ with $du=\lambda\,\omega$; orient $u$ so that $x\cdot\nabla u>0$.
- Strict negativity on the hyperplane gives positive curvature of the level sets of $u$, hence strict quasiconcavity on a small convex neighborhood.

## Sources

- Antonelli (1886), Sulla teoria matematica della economia politica, Pisa; Hurwicz (1971), On the problem of integrability of demand functions, in Chipman et al. (eds), Preferences, Utility, and Demand.
- Integrability conditions for direct demand: [Ville (1951), The existence-conditions of a total utility function, Review of Economic Studies 19](https://doi.org/10.2307/2295741)

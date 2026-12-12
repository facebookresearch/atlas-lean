# Inverse demand and the Antonelli matrix

Inverse demand gives, for each bundle, the income-normalized prices at which that bundle is chosen; its compensated Jacobian, the Antonelli matrix, plays for inverse demand the role the Slutsky matrix plays for direct demand.

**Setting.** Fix $n\ge2$ goods and a nonempty open set $X\subseteq\mathbb{R}^n_{++}$. An *income-normalized inverse demand* is a map $P:X\to\mathbb{R}^n_{++}$ of class $C^1$ with $P(x)\cdot x=1$ for all $x\in X$. The vector $P(x)$ is read as the price vector divided by income, $p/m$ with $m>0$, at which $x$ is demanded; by homogeneity of degree zero of demand only $p/m$ matters.

**Definition (Antonelli matrix).** The Antonelli matrix of $P$ at $x\in X$ is the $n\times n$ matrix $A(x)=(a_{ij}(x))$ with

$$
a_{ij}(x)=\frac{\partial P_i}{\partial x_j}(x)-P_j(x)\sum_{k=1}^{n}x_k\frac{\partial P_i}{\partial x_k}(x),\qquad i,j=1,\dots,n,
$$

equivalently $A(x)=DP(x)\bigl(I-x\,P(x)^{\top}\bigr)$.

Because $P(x)\cdot x=1$, every Antonelli matrix satisfies $A(x)\,x=0$. If $P(x)=\nabla u(x)/(x\cdot\nabla u(x))$ for a $C^2$ function $u$ with $x\cdot\nabla u(x)>0$, then

$$
A(x)=\frac{1}{x\cdot\nabla u(x)}\bigl(I-P(x)x^{\top}\bigr)\nabla^2u(x)\bigl(I-xP(x)^{\top}\bigr),
$$

which is symmetric.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Ville (1951), The existence-conditions of a total utility function, Review of Economic Studies 19](https://doi.org/10.2307/2295741)
- [Houthakker (1950), Revealed preference and the utility function, Economica 17](https://doi.org/10.2307/2549382)

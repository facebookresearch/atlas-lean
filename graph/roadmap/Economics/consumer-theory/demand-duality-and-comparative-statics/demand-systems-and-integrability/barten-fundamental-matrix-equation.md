# Barten's fundamental matrix equation

Differentiating the first-order conditions of utility maximization gives one matrix equation, with the bordered Hessian of utility on the left, that determines all income and price derivatives of demand and of the marginal utility of income.

**Setting.** Let $u$ be $C^2$ on an open set $U\subseteq\mathbb{R}^n_{++}$. Suppose demand $x(p,m)\in U$ and a multiplier $\lambda(p,m)>0$ are continuous at $(p^0,m^0)$ and satisfy $\nabla u(x)=\lambda p$ and $p\cdot x=m$ near $(p^0,m^0)$, and that the bordered Hessian

$$
\mathcal{H}=\begin{pmatrix}\nabla^2u(x)&p\\p^{\top}&0\end{pmatrix}
$$

is nonsingular at $(p^0,m^0)$.

**Theorem (Barten 1964).** Near $(p^0,m^0)$, $x$ and $\lambda$ are $C^1$ and

$$
\begin{pmatrix}\nabla^2u(x)&p\\p^{\top}&0\end{pmatrix}\begin{pmatrix}D_mx&D_px\\-D_m\lambda&-D_p\lambda\end{pmatrix}=\begin{pmatrix}0&\lambda I\\1&-x^{\top}\end{pmatrix}.
$$

Writing $\mathcal{H}^{-1}=\begin{pmatrix}K&k\\k^{\top}&k_0\end{pmatrix}$ with $K$ symmetric, this yields $D_mx=k$ and $D_px=\lambda K-k\,x^{\top}$, so the Slutsky matrix is $D_px+(D_mx)\,x^{\top}=\lambda K$. Here $K$ is symmetric, $Kp=0$, and $K$ is negative semidefinite when $\nabla^2u$ is negative definite on $\{v:p\cdot v=0\}$.

## Depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Proof depends on

- [Utility-maximizing (Marshallian) demand](../../duality-of-expenditure-and-indirect-utility/is-marshallian-demand.md)

## Sources

- [Barten (1964), Consumer demand functions under conditions of almost additive preferences, Econometrica 32](https://doi.org/10.2307/1913731)

# Jet functions of a scalar analytic differential equation

Let $U\subseteq\mathbb C\times\mathbb C$ be open and let $f:U\to\mathbb C$ be complex differentiable on $U$ as a function of $(z,v_0)$. For $j\ge1$ put $U_j=\{(z,v_0,\ldots,v_{j-1})\in\mathbb C^{j+1}: (z,v_0)\in U\}$. The jet functions $F_j:U_j\to\mathbb C$ of the equation $w'=f(z,w)$ are $F_1(z,v_0)=f(z,v_0)$ and, for $j\ge1$,

$$
F_{j+1}(z,v_0,\ldots,v_j)=\partial_z F_j(z,v_0,\ldots,v_{j-1})+\sum_{k=0}^{j-1}v_{k+1}\,\partial_{v_k}F_j(z,v_0,\ldots,v_{j-1}),
$$

where $\partial_z$ and $\partial_{v_k}$ are complex partial derivatives. Thus $F_{j+1}$ is the derivative of $F_j$ along a curve whose $k$-th coordinate has derivative $v_{k+1}$.

## Depends on

- [Analytic initial-value problem in the complex domain](analytic-initial-value-problem.md)
- [Fréchet derivative at a point](../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md): complex partial derivatives.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §4.1, the recursion (4.19) in Theorem 4.3, p. 115.

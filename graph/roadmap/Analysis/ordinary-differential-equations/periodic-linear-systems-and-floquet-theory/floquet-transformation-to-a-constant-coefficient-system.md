# Floquet transformation to a constant-coefficient system

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$. Write $\exp(B) = \sum_{k \ge 0} B^k / k!$ for the exponential of a square matrix $B$.

Fix $t_0 \in \mathbb{R}$ and let $Q(t_0) \in \mathbb{C}^{n \times n}$ and $P(\cdot, t_0) : \mathbb{R} \to \mathbb{C}^{n \times n}$ be as in Floquet's theorem: $P(t + T, t_0) = P(t, t_0)$ for every $t$, $P(t_0, t_0) = I$, and $\Pi(t, t_0) = P(t, t_0) \exp((t - t_0) Q(t_0))$ for every $t$. Then $P(t, t_0)$ is invertible for every $t$, and the change of variables $y(t) = P(t, t_0)^{-1} x(t)$ turns the system $\dot x = A(t) x$ into the system with constant coefficients

$$
\dot y(t) = Q(t_0)\, y(t).
$$

That is, a function $x : \mathbb{R} \to \mathbb{C}^n$ is differentiable with $\dot x(t) = A(t) x(t)$ for every $t$ if and only if $y$ is differentiable with $\dot y(t) = Q(t_0) y(t)$ for every $t$.

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.
- [Floquet's theorem](floquet-s-theorem.md): the factors $P(\cdot, t_0)$ and $Q(t_0)$.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/exponential-of-a-matrix/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.

## Proof depends on

- [Floquet's theorem](floquet-s-theorem.md)

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §3.6, Corollary 3.18 and (3.128), p. 93, for the invertible change of variables; its proof is posed as an exercise in Problem 3.42, p. 97.

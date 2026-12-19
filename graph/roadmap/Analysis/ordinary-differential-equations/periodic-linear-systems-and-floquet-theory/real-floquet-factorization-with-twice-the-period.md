# Real Floquet factorization with twice the period

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$. Write $\exp(B) = \sum_{k \ge 0} B^k / k!$ for the exponential of a square matrix $B$.

Then for every $t_0 \in \mathbb{R}$ there are a real matrix $\tilde Q(t_0) \in \mathbb{R}^{n \times n}$ and a function $\tilde P(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ with period $2T$, $\tilde P(t + 2T, t_0) = \tilde P(t, t_0)$ for every $t \in \mathbb{R}$, such that

$$
\Pi(t, t_0) = \tilde P(t, t_0) \exp\big((t - t_0)\, \tilde Q(t_0)\big) \qquad \text{for every } t \in \mathbb{R}.
$$

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/exponential-of-a-matrix/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.

## Proof depends on

- [Floquet's theorem](floquet-s-theorem.md): the same construction with the period $2T$ of $A$.
- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md): $\Pi(t_0 + 2T, t_0) = \Pi(t_0 + T, t_0)^2$.
- [Existence of matrix logarithms](matrix-logarithm-existence.md): part 3, a real logarithm of the square of an invertible real matrix.

## Sources

- G. Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS GSM 140, author’s preliminary version, §3.6, (3.120), p. 91, Corollary 3.16 and the preceding paragraph, pp. 92–93, for the real factorization. The product over two periods uses the composition law (3.88), p. 82, as well as shift invariance to identify the two factors; it is not shift invariance alone.

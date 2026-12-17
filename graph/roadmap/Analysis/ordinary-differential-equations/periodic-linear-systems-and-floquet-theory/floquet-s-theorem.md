# Floquet's theorem

Let $n \ge 1$ and $T > 0$, and let $A : \mathbb{R} \to \mathbb{R}^{n \times n}$ be continuous and $T$-periodic, $A(t + T) = A(t)$ for every $t \in \mathbb{R}$. For $t_0 \in \mathbb{R}$ let $\Pi(\cdot, t_0) : \mathbb{R} \to \mathbb{R}^{n \times n}$ be the principal matrix solution of $\dot x = A(t) x$ at $t_0$, the solution of $\partial_t \Pi(t, t_0) = A(t)\, \Pi(t, t_0)$ with $\Pi(t_0, t_0) = I$, so that $t \mapsto \Pi(t, t_0) x_0$ is the solution with value $x_0$ at $t_0$. Write $\exp(B) = \sum_{k \ge 0} B^k / k!$ for the exponential of a square matrix $B$.

Then for every $t_0 \in \mathbb{R}$ there are a matrix $Q(t_0) \in \mathbb{C}^{n \times n}$ and a function $P(\cdot, t_0) : \mathbb{R} \to \mathbb{C}^{n \times n}$ with the period of $A$, $P(t + T, t_0) = P(t, t_0)$ for every $t \in \mathbb{R}$, and with $P(t_0, t_0) = I$, such that

$$
\Pi(t, t_0) = P(t, t_0) \exp\big((t - t_0)\, Q(t_0)\big) \qquad \text{for every } t \in \mathbb{R}.
$$

## Depends on

- [Fundamental matrix of a linear system](../linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): the principal matrix solution $\Pi(\cdot, t_0)$.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/exponential-of-a-matrix/commuting-matrix-exponentials/exponential-product-law.md): the matrix exponential is the sum of the series with terms $X^k/k!$.

## Proof depends on

- [Shift invariance of the principal matrix solution of a periodic linear system](principal-matrix-solution-of-a-periodic-system-is-shift-invariant.md)
- [Existence of matrix logarithms](matrix-logarithm-existence.md): part 1, applied to the monodromy matrix $\Pi(t_0 + T, t_0)$.
- [Liouville's formula for the principal matrix solution](../linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md): the monodromy matrix has nonzero determinant.
- [The exponential product law](../../../LinearAlgebra/determinants-and-matrix-identities/exponential-of-a-matrix/commuting-matrix-exponentials/exponential-product-law.md): the exponentials of scalar multiples of $Q(t_0)$ combine in (3.124).

## Sources

- G. Teschl, *Ordinary Differential Equations and Dynamical Systems*, Graduate Studies in
  Mathematics 140, American Mathematical Society (2012), Theorem 3.15 (Floquet), §3.6, p. 92, with its derivation (3.119)–(3.124), pp. 91–92, in the
  [author's preliminary version](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf).

# The Stein equation: series solution and uniqueness

Let $M \in \mathbb{C}^{n \times n}$ and $N \in \mathbb{C}^{m \times m}$ be convergent (every eigenvalue of modulus less than $1$), and let $W \in \mathbb{C}^{n \times m}$. Then the Stein equation

$$X = M^\top X N + W$$

has exactly one solution $X \in \mathbb{C}^{n \times m}$, namely

$$X = \sum_{k = 0}^{\infty} (M^\top)^k\, W\, N^k ,$$

and the series converges absolutely. With $M = N = A$ square and $W = -Q$ this is the discrete Lyapunov equation $A^\top P A - P = Q$; for real $A$ that case is the existing page listed under Background. The transpose $M^\top$ is the ordinary transpose, without complex conjugation.

## Background

- [Discrete Lyapunov equation for convergent matrices](discrete-lyapunov-equation.md): the real case $M = N = A$, $W = -Q$, with definiteness of the solution

## Sources

- B. D. O. Anderson and J. B. Moore, *Optimal Filtering*, Prentice-Hall, 1979, <https://users.cecs.anu.edu.au/~john/papers/BOOK/B02.PDF>, Section 4.2, Lemma 2.1 (the series $\sum_k F^k A (F^\top)^k$ converges when every eigenvalue of $F$ has modulus less than $1$, p. 64) and the existence and uniqueness argument in the proof of Theorem 2.1 for $P - F P F^\top = Q$ (pp. 64–65).

# Proper position in both orders forces proportionality

Let $n\ge1$ be an integer. Suppose $P,Q\in\mathbb R[z_1,\ldots,z_n]$ are nonzero and real stable, meaning that neither vanishes when every coordinate lies in the open upper half-plane. Write $P\ll Q$ when $Q+iP$ is stable, where $i$ is the imaginary unit. If both $P\ll Q$ and $Q\ll P$ hold, then there exists $c\in\mathbb R$ with $P=cQ$ as polynomials.

## Depends on

- [Real stable polynomials](../is-real-stable.md)
- [Proper position of real polynomials in several variables](proper-position-in-several-variables.md)

## Proof depends on

- For $1\le j\le n$, write $W_j[P,Q]=(\partial_j P)Q-P(\partial_j Q)$. Theorem 1.9 gives $W_j[P,Q]\le0$ on $\mathbb R^n$ for $P\ll Q$ and the opposite inequality for $Q\ll P$.
- The quotient rule and the characteristic-zero fact that a rational function with all first partial derivatives zero is constant. A polynomial vanishing on a nonempty real open set is identically zero.

## Sources

- Julius Borcea and Petter Brändén, [*The Lee–Yang and Pólya–Schur programs. I. Linear operators preserving stability*](https://arxiv.org/pdf/0809.0401v3), arXiv:0809.0401v3 (13 March 2009), Definition 1.1, p. 4, and Definition 1.2, Theorem 1.9 and Corollary 1.10 with its proof, p. 8. The [arXiv record](https://arxiv.org/abs/0809.0401v3) identifies this as the final version for *Inventiones Mathematicae* and gives the journal reference.

# Orthonormal expansion of a Bergman kernel slice in norm

**Lemma (Lebl, §5.2, proof of Proposition 5.2.5, p. 163).** Let $U\subseteq\mathbb C^n$ be a domain, let $K_U$ be its volume Bergman kernel, and let $(\varphi_j)_{j\in I}$ be an orthonormal basis of the space $A^2(U)$ of square-integrable holomorphic functions. For every fixed $w\in U$,

$$K_U(\cdot,\bar w)=\sum_{j\in I}\overline{\varphi_j(w)}\,\varphi_j,$$

with convergence in the $A^2(U)$ norm.

## Depends on

- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)

## Proof depends on

- [The Bergman space is a closed Hilbert subspace of the volume L² space](closed-hilbert-subspace.md): the orthonormal basis expansion converges in the volume norm.
- [Conjugate symmetry and holomorphy of the volume Bergman kernel](holomorphy-and-conjugate-symmetry.md): the fixed slice $K_U(\cdot,\bar w)$ is the vector representing evaluation at $w$.
- [The Bergman kernel represents interior evaluation by a volume integral](kernel-reproducing-evaluation.md): reproduction and conjugate symmetry identify the coefficient of $\varphi_j$ as $\overline{\varphi_j(w)}$.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, proof of Proposition 5.2.5, p. 163, computes the coefficients and states convergence in the volume norm for a fixed second parameter.

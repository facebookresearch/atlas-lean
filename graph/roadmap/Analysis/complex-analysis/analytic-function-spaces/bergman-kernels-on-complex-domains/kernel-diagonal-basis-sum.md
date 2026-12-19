# The Bergman kernel diagonal is the sum of squared basis values

**Lemma (Lebl, §5.2, proof of Proposition 5.2.5, p. 164).** Let $U\subseteq\mathbb C^n$ be a domain, let $K_U$ be its volume Bergman kernel, and let $(\varphi_j)_{j\in I}$ be an orthonormal basis of the space $A^2(U)$ of square-integrable holomorphic functions. For every $z\in U$,

$$K_U(z,\bar z)=\sum_{j\in I}|\varphi_j(z)|^2.$$

## Depends on

- [The volume Bergman space of a domain in several variables](square-integrable-holomorphic-functions.md)
- [The volume Bergman kernel and the conjugate domain](kernel-convention.md)

## Proof depends on

- [Orthonormal expansion of a Bergman kernel slice in norm](kernel-slice-orthonormal-expansion-in-norm.md): fix the slice parameter at $z$.
- [The Bergman norm controls the supremum on every compact subset](compact-evaluation-bound.md): norm convergence implies pointwise convergence; evaluating the slice at $z$ gives the squared basis values.

## Sources

- Jiří Lebl, [*Tasty Bits of Several Complex Variables*](https://www.jirka.org/scv/scv.pdf), v4.5 (December 9, 2026), §5.2, Lemma 5.2.1, p. 161, and proof of Proposition 5.2.5, pp. 163–164. The diagonal identity is displayed on p. 164 after the passage from norm convergence to pointwise convergence.

# Power basis of a polynomial quotient over a field

Let $F$ be a field, $f \in F[X]$ a nonzero polynomial of degree $n$, and $x$ the class of $X$ in the quotient algebra $F[X]/(f)$. The powers $(x^i)_{0 \le i < n}$ form an $F$-basis of this algebra. In other words, each class has a unique expression

$$
\sum_{i=0}^{n-1} a_i x^i, \qquad a_i \in F.
$$

No irreducibility or monicity assumption on $f$ is needed. If $n=0$, the quotient is zero and the basis is empty.

## Sources

- Mathlib, [`AdjoinRoot.powerBasis`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/AdjoinRoot.lean#L794-L818), for every nonzero $f$.
- J. S. Milne, [*Fields and Galois Theory*](https://www.jmilne.org/math/CourseNotes/FT.pdf), v5.10 (September 2022), Chapter 1, item 1.6, p. 10, for division by any nonzero polynomial, and part (b), equation (2), p. 16, for the basis when $f$ is monic.

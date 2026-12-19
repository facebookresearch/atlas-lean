# A fixed quartic difference between polynomial cubes and squares

Fix a prime $p>3$, write $\mathbb F_p=\mathbb Z/p\mathbb Z$, and let $t$ be an indeterminate.

**Theorem.** For every positive integer $N$, there exist an integer $M\ge N$ and polynomials $f,g\in\mathbb F_p[t]$ such that

$$
\deg f=2M,\qquad \deg g=3M,\qquad f^3-g^2=-(t^2-1)^2.
$$

The last equality is an identity of polynomials, not just equality of their values on $\mathbb F_p$: the same quartic occurs for unbounded $M$ at each fixed $p$.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md) gives the coefficient field for $n=1$; the construction uses no extension of that prime field.
- [Polynomials in one variable over a semiring](../../univariate-polynomial-arithmetic/polynomial-ring.md) gives the ring in which the identity holds; the degree of each nonzero polynomial is its largest exponent with nonzero coefficient.

## Proof depends on

- In Example 2.2 (pp. 4–5), take $q=p^{2e}=6\lambda+1$ with $e\ge1$ and put $f=(t^2-1)^{2\lambda+1}$ and $g=t^q(t^2-1)$; the Frobenius identity $(t^2-1)^q=t^{2q}-1$ gives the stated difference with $M=2\lambda+1$ tending to infinity.
- [The fixed quartic pair at an admissible prime power](fixed-quartic-pair-at-an-admissible-prime-power.md)

## Related results

- [Mestre's square decomposition](../mestre-monic-square-decomposition.md) writes a monic polynomial of even degree as a square minus a lower-degree remainder; the result here fixes the remainder for a family of cubes.
- [Mestre's square decomposition, including the quadratic case](../mestre-monic-square-decomposition-genera.md) includes the degree-two endpoint of that decomposition.

## Expansion


The quartic seed identity and its prime-power normalization give explicit witnesses and their exact degrees. Formalize the unbounded-degree step: for each positive integer $N$, choose a positive integer $e$ such that $q=p^{2e}$ gives $M=(q+2)/3\ge N$, and use the resulting pair over $\mathbb F_p$.

## Sources

- Matthias Schütt and Andreas Schweizer, [*On Davenport–Stothers inequalities and elliptic surfaces in positive characteristic*](https://doi.org/10.1093/qmath/ham048), *Q. J. Math.* **59** (2008), no. 4, 499–522. Locators refer to [arXiv:math/0608427v3](https://arxiv.org/pdf/math/0608427v3): Theorem 1.2(a), pp. 1–2; Frobenius construction in Example 2.2, pp. 4–5.

# A subspace polynomial relative to a finite field

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Consider a polynomial over $F$ of the $q$-linearized form $L(X)=\sum_{j=0}^k a_j X^{q^j}$ with $a_j\in F$. A monic such polynomial is a **subspace polynomial relative to $F$** when it divides $X^{q^n}-X$ in $F[X]$. The powers in the displayed form are ordinary exponents, beginning with $X^{q^0}=X$; $a_0$ is the coefficient of $X$, not a constant term.

## Depends on

- [The Galois field with pⁿ elements](../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Field](../../rings-and-fields/field.md)
- [Polynomials in one variable over a semiring](../../polynomials/univariate-polynomial-arithmetic/polynomial-ring.md)

## Proof depends on

None; this is a definition.

## Expansion

Use the indicated coefficient field and divisibility in its polynomial ring. The prime-field additive-polynomial case is related reading, not a restriction of the coefficients here.

## Related results

- [Additive polynomials over $\mathbb{F}_p$](../../../Logic/model-theory/part-01/diophantine-definability-with-additive-polynomia/additive-polynomials.md)
- [A reduced polynomial vanishing on the whole field grid is zero](https://github.com/facebookresearch/atlas-lean/blob/6d0e3ebb925930101b05a8e2d927c6bbf73aa67d/graph/roadmap/FieldTheory/finite-fields/permutation-polynomials/polynomial-functions-over-finite-fields/vanishing-test.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, standing notation on p. 2 and Definitions 1 and 2(1), p. 3.

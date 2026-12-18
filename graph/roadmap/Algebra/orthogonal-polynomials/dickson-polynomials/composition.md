# Composition multiplies the indices at parameter one

Over any commutative ring $R$ with identity, write $D_n=D^{(1)}_n(X;1)$. For any natural numbers $m,n$,

$$D_{mn}=D_m\circ D_n\quad\text{in }R[X].$$

The right side substitutes $D_n$ for $X$ in $D_m$. The indices need not be positive or coprime, and the ring need not contain an inverse of two.

## Remarks

- [Dickson polynomials with a kind and a parameter](recurrence.md)
- [Substitution of one univariate polynomial into another](https://github.com/facebookresearch/atlas-lean/blob/357824f40639979666a10d1c360277dbd556c76d/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/composition.md)
- [Ritt’s power and Chebyshev forms for coprime composition degrees](https://github.com/facebookresearch/atlas-lean/blob/357824f40639979666a10d1c360277dbd556c76d/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/functional-decomposition-of-polynomials/second-theorem.md)

## Sources

- Mark Giesbrecht, [*Some Results on the Functional Decomposition of Polynomials*](https://arxiv.org/pdf/1004.5433v1), 1988 thesis, arXiv:1004.5433v1, Theorem 1.12, p. 27, for composition of the classically normalized first-kind Chebyshev polynomials over fields.
- Antonia W. Bluher, [*Permutation properties of Dickson and Chebyshev polynomials with connections to number theory*](https://arxiv.org/pdf/1707.06877v2), arXiv:1707.06877v2 (31 January 2018), §9, p. 22, (44), for the change of normalization. The pinned Dickson statement applies directly over any commutative ring.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [Polynomial.dickson_one_one_mul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/Polynomial/Dickson.lean#L182 "Polynomial.dickson_one_one_mul").

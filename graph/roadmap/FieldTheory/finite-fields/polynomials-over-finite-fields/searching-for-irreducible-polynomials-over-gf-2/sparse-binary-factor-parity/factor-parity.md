# Bluher’s factor-count parity theorem

Let $n$ be positive and odd, and let $f=X^n+\sum_{i\in S}X^i+1$ over $\mathbb F_2$. Each $i\in S$ must be odd and strictly between $0$ and $n/3$, or strictly between $0$ and $n$ and congruent to $n$ modulo four. Then $f$ has no repeated roots. The number of its monic irreducible factors over $\mathbb F_2$ is

- odd if $n\equiv\pm1\pmod8$;
- even if $n\equiv\pm3\pmod8$.

The even case rules out irreducibility. The odd case specifies parity, not that the number of factors is one.

## Depends on

- [The allowed exponents and the zero–one lift](allowed-exponents.md)
- [Double root criterion](../../../../../Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md), for repeated roots over a splitting field.
- [Undergraduate ring theory: a reading guide](../../../../../RingTheory/commutative-rings/undergraduate-ring-theory-reading-guide.md), §§6–7, for factorization and polynomials over a field.

## Proof depends on

- [The discriminant residues of the zero–one lift](lift-discriminant.md)
- [Factor parity from the discriminant of a monic lift](stickelberger-swan.md)

## Expansion

The discriminant reduces with the coefficients: the two odd residues upstairs both give a nonzero discriminant over the binary field. This supplies the squarefreeness hypothesis before the parity theorem for a monic lift is used.

## Related results

- [A basis of the fixed algebra counts irreducible factors](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/dimension-counts-the-factors.md)
- [Coefficient maps preserve the resultant at fixed sizes](https://github.com/facebookresearch/atlas-lean/blob/fb5cd82b1e7562c5fc6af61cfa2b13f9286db6ea/graph/roadmap/Algebra/polynomials/univariate-polynomial-arithmetic/resultants-linear-factors-and-polynomial-ideals/resultant-under-coefficient-maps.md)

## Sources

- A. W. Bluher, [*A Swan-like Theorem*](https://arxiv.org/pdf/math/0406538v2), Finite Fields and Their Applications 12 (2006), 128–138; arXiv:math/0406538v2, §1, main theorem and (1), pp. 1–2; §3, pp. 3–4, for the reduction of the lifted discriminant and the use of the Stickelberger–Swan theorem recalled in §2, p. 3.

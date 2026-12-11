# All roots of a nonzero linearized polynomial have the same multiplicity

Let $q$ be a prime power and $2<k<n$. Suppose a nonzero $q$-linearized polynomial $L(X)=\sum_{j=0}^{k} a_j X^{q^j}$ has splitting field $F=\mathbb F_{q^n}$. Its roots in $F$ form a vector subspace over $\mathbb F_q$. There is an integer $t\geq0$ such that every root has multiplicity $q^t$. In particular the exponent $t$ is common to all roots; the polynomial need not be monic or have simple roots.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md)
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/splitting-field-existence.md)
- [Submodule](../../modules/submodule.md)
- [Field](../../rings-and-fields/field.md)

## Proof depends on

- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/splitting-field-existence.md)
- [Submodule](../../modules/submodule.md)

## Expansion

One needs the subspace theorem for the roots of a linearized polynomial and the equal-multiplicity assertion in that theorem. Its scalar field is the field of $q$ elements.

## Related results

- [The cardinal-power endomorphism of a finite-field algebra](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/frobenius-over-the-base-field.md)
- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Theorem 1, p. 3, recalled there from finite-field theory; the hypothesis is on the splitting field.

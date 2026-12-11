# All roots of a nonzero linearized polynomial have the same multiplicity

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Let $L(X)=\sum_{j=0}^{k} a_j X^{q^j}\in F[X]$ be nonzero and suppose its splitting field over $F$ is $F$ itself. Its roots in $F$ form a vector subspace over $\mathbb F_q$. There is an integer $t\geq0$ such that every root has multiplicity $q^t$. In particular the exponent $t$ is common to all roots; the polynomial need not be monic or have simple roots.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md), only for the displayed general $q$-linearized form; monicity and divisibility are not hypotheses here.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/splitting-field-existence.md)
- [Submodule](../../modules/submodule.md)
- [Field](../../rings-and-fields/field.md)

## Proof depends on

## Expansion

The missing ingredients are the $\mathbb F_q$-linearity of the polynomial on its splitting field and the multiplicity calculation at its least nonzero coefficient index. Section II recalls the result as Theorem 1 (p. 3) without giving its proof.

## Related results

- [The cardinal-power endomorphism of a finite-field algebra](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/frobenius-over-the-base-field.md)
- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; arXiv:1404.7739v3, §II, Theorem 1, p. 3, recalled there from finite-field theory; the hypothesis is on the splitting field.

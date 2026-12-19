# All roots of a nonzero linearized polynomial have the same multiplicity

Let $q$ be a prime power, let $2<k<n$, and put $F=\mathbb F_{q^n}$. Let $L(X)=\sum_{j=0}^{k} a_j X^{q^j}\in F[X]$ be nonzero and suppose its splitting field over $F$ is $F$ itself. Its roots in $F$ form a vector subspace over $\mathbb F_q$. There is an integer $t\geq0$ such that every root has multiplicity $q^t$. In particular the exponent $t$ is common to all roots; the polynomial need not be monic or have simple roots.

## Depends on

- [A subspace polynomial relative to a finite field](subspace-polynomial.md), only for the displayed general $q$-linearized form; monicity and divisibility are not hypotheses here.
- [Every polynomial over a field has a splitting field](../../../FieldTheory/extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [Submodule](../../modules/submodule.md)
- [Field](../../rings-and-fields/field.md)

## Proof depends on

- [Double root criterion](../taylor-expansion-and-double-roots/eval-and-derivative-eval-eq-zero-iff.md)
- [The $q$-th power map is an automorphism fixing exactly $\mathbb{F}_q$](../../../FieldTheory/finite-fields/structure-of-finite-fields/frobenius-is-an-automorphism.md)

## Expansion

The remaining steps are to express $L$ as a common $q^t$th power with a nonzero linear coefficient in the inner polynomial, where $t$ is the first index with $a_t\ne0$, and to identify its roots as the kernel of an $\mathbb F_q$-linear map. Frobenius on the coefficient field and the double-root criterion supply the coefficient roots and the simple-root test, respectively.

## Related results

- [The cardinal-power endomorphism of a finite-field algebra](https://github.com/facebookresearch/atlas-lean/blob/e28ce4761f48ad0e462db9f5215d4e7e8ab34cce/graph/roadmap/FieldTheory/finite-fields/berlekamp-algebra-and-factorization/frobenius-over-the-base-field.md)
- [Taking a Frobenius power term by term in a finite sum](https://github.com/facebookresearch/atlas-lean/blob/a3528b67432abc566e98f4edc85fb6cafedb788c/graph/roadmap/Algebra/rings-and-fields/frobenius-endomorphism-basics/finite-sums.md)

## Sources

- E. Ben-Sasson, T. Etzion, A. Gabizon and N. Raviv, [*Subspace Polynomials and Cyclic Subspace Codes*](https://arxiv.org/pdf/1404.7739v3), IEEE Trans. Inform. Theory 62 (2016), 1157–1165; locators in arXiv:1404.7739v3, §II, Theorem 1, p. 3. The account in v3 states the root-space and equal-multiplicity result as Theorem 1 and attributes it to Lidl and Niederreiter; it does not supply their proof.
- R. Lidl and H. Niederreiter, *Finite Fields*, Encyclopedia of Mathematics and its Applications 20, Theorem 3.50, p. 108, as cited in Ben-Sasson–Etzion–Gabizon–Raviv, arXiv:1404.7739v3, §II, Theorem 1, p. 3. (not read; unverified)

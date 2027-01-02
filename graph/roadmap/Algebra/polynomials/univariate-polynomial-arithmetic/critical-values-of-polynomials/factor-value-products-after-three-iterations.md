# Square products of factor values after three quadratic iterates

Let $f\in\mathbb F_q[X]$ be a monic quadratic, where $\mathbb F_q$ has odd characteristic. Define $b_0$ to be the unique zero of $f'$ and $b_{i+1}=f(b_i)$. Assume $b_0,b_1,b_2,b_3$ are pairwise distinct and $f(b_3)=b_3$, so the critical orbit has exact tail length $3$ and period $1$.

Let $g\in\mathbb F_q[X]$ be monic and irreducible of even degree. Suppose neither $g(b_1)$ nor $g(b_2)$ is a square in $\mathbb F_q$. Then for each monic irreducible factor $H$ of $g(f(f(f(X))))$ in $\mathbb F_q[X]$, there is a $u\in\mathbb F_q$ with

$$H(b_1)H(b_2)=u^2.$$

The conclusion is about the product, not about either factor value separately.

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md), for the finite coefficient field.
- [Polynomials in one variable over a semiring](../polynomial-ring.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)
- [Finitely many critical values](finite-set-of-critical-value.md), for critical points and their images.
- [Preperiodic point of a given type](../../../../Dynamics/topological-symbolic-dynamics/preperiodic-points-and-grand-orbits/is-preperiodic-pt-of-type.md), for the orbit relation; the tail length and period here are the **least** such lengths.

## Proof depends on

- [Non-squares in a finite field](../../../../GroupTheory/linear-groups/dickson-s-classification-of-finite-subgroups-of/exists-eq-mul-mul-self-of-not-is-square.md), for square classes of nonzero values in the base field.
- [The Galois group acts faithfully on the roots](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/faithful-permutation-of-roots.md), for the action on the roots in a splitting field.
- [Polynomial evaluation commutes with the Frobenius power](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md), for Frobenius acting compatibly with polynomial evaluation.
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md), for recognizing coefficients fixed by the Galois group as elements of the base field.
- [Critical-orbit identities for a quadratic with tail length three](critical-orbit-identities-tail-three.md)
- [First splitting at the third quadratic iterate](first-splitting-at-third-quadratic-iterate.md)
- [Frobenius permutes paired fibers of a third-iterate factor](frobenius-paired-fibers-third-iterate.md)
- [The symmetric fiber-value polynomial lies over the base field](symmetric-fiber-value-polynomial-over-base-field.md)

## Expansion


If $g(b_3)$ is a nonsquare, Remark 1.8 (p. 167) gives irreducibility of the third composition and equality of its values at $b_1$ and $b_2$. If $g(b_3)$ is a square, the proof uses the reflected factorization, the orbit identities, and the $Q$-form of Corollary 3.2 with $S(U,V)=U+V$ to place the polynomial of centered fiber sums in the base field (p. 176). It remains to justify separability for the fiber argument and to express each factor-value product as a square in $\mathbb F_q$.

## Related results

- [Fibers of a composition iterate](https://github.com/facebookresearch/atlas-lean/blob/b8be99fb6537bc582fa7e5df56e944a6ed7d077e/graph/roadmap/Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/critical-values-of-iterated-polynomial-fibers/iterate-fibers.md) uses the same convention of iterating by composition.

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178. Orbit notation on p. 165, Definition 1.1 on p. 166 and Theorem 1.7 on p. 167; proof on pp. 174–177.

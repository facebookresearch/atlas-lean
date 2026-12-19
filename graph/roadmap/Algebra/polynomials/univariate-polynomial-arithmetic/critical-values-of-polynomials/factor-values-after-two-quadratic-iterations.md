# Square values of factors after two quadratic iterates

Let $f\in\mathbb F_q[X]$ be a monic quadratic over a finite field of odd characteristic. Starting at the unique zero $b_0$ of $f'$, put $b_{i+1}=f(b_i)$. Suppose the critical orbit has exact tail length $2$ and period $n\ge 1$: the points $b_0,\ldots,b_{n+1}$ are pairwise distinct and $b_{n+2}=b_2$.

Let $g\in\mathbb F_q[X]$ be monic and irreducible of even degree. Assume that $g(b_1)$ is not a square in $\mathbb F_q$ and that $g(b_2)$ is a square there. For every monic irreducible factor $H$ of $g(f(f(X)))$ in $\mathbb F_q[X]$, there exists $u\in\mathbb F_q$ such that

$$H(b_n)=u^2.$$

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
- [Critical-orbit identity for tail length two](tail-two-critical-orbit-identity.md)
- [Reflected factors at the second quadratic iterate](reflected-factors-at-second-quadratic-iterate.md)
- [Paired fiber sums descend to the base field](paired-fiber-sums-descend.md)

## Expansion


The supporting lemmas give the critical-orbit identity, the reflected factorization, and descent for the polynomial of paired fiber sums. To complete the proof of Goksel’s Theorem 1.3 (pp. 172–173), use the one-step criteria in §2 (p. 168) to establish irreducibility at the first iterate and reducibility at the second, and verify the separability hypothesis for the pairing lemmas. Then use the paired-root product calculation and the even degree of $g$ to show that one factor value is a square, and use the nonzero square product $g(b_2)$ to obtain the same conclusion for its reflected partner.

## Related results

- [Fibers of a composition iterate](https://github.com/facebookresearch/atlas-lean/blob/b8be99fb6537bc582fa7e5df56e944a6ed7d077e/graph/roadmap/Algebra/zeros-of-polynomials/taylor-expansion-and-double-roots/critical-values-of-iterated-polynomial-fibers/iterate-fibers.md) uses the same convention of iterating by composition.

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178. Orbit notation on p. 165, Definition 1.1 and Theorem 1.3 on p. 166; proof on pp. 172–173.

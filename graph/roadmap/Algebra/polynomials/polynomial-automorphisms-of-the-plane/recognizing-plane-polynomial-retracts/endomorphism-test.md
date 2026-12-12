# A generator test using an endomorphism of the polynomial plane

Let $K$ be a field of characteristic zero, let $A=K[x,y]$, and take a nonconstant $p\in A$. The subalgebra $K[p]$ is a retract of $A$ if and only if there exists a $K$-algebra endomorphism $\varphi:A\to A$ for which

$$\varphi(p)=x.$$

A retraction onto $K[p]$ fixes $K[p]$ pointwise. The endomorphism in the displayed test is not required to be invertible.

## Depends on

- [A normal form for a generator of a plane polynomial retract](normal-form.md)
- [Regular functions](../../polynomial-maps-between-affine-spaces/regular-function.md), for a polynomial substitution defining a $K$-algebra endomorphism.

## Proof depends on

- [A normal form for a generator of a plane polynomial retract](normal-form.md)
- [Composition of regular functions](../../polynomial-maps-between-affine-spaces/comp.md), for composing the normalizing automorphism with the substitution fixing $x$ and sending $y$ to zero.
- In the reverse direction, equation (1) of the proof on v1 p. 5 gives a composite endomorphism with image $K[p]$ which fixes $p$. It therefore fixes every polynomial in $p$, as required by the retract convention (R2).

## Expansion

Formalize the two-variable equivalence in Shpilrain–Yu, Corollary 1.2 (v1, p. 2; proof p. 5).

## Related results

- [Counting plane polynomial automorphisms by degree](https://github.com/facebookresearch/atlas-lean/blob/aab923fce9d3ef0f40dc6bd9f30d2f9bece2505f/graph/roadmap/Algebra/polynomials/polynomial-automorphisms-of-the-plane/counting-plane-polynomial-automorphisms-by-degre/README.md)

## Sources

- Vladimir Shpilrain and Jie-Tai Yu, [*Polynomial Retracts and the Jacobian Conjecture*](https://doi.org/10.1090/S0002-9947-99-02251-5), *Transactions of the American Mathematical Society* 352 (2000), no. 1, 477–484. Read as [arXiv:math/9701210v1](https://arxiv.org/abs/math/9701210v1); locators refer to that version: §1, (R1)–(R2), p. 1, and Corollary 1.2, p. 2 (two-variable equivalence only); §2, proof, p. 5.

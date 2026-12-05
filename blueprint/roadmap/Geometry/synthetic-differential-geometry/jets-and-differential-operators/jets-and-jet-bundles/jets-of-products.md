# Jets into products

Work in a topos $\mathcal E$ with a commutative $\mathbb Q$-algebra object $R$
satisfying the KL axioms for $D_k(V)$ and $\tilde D(m,n)$, and the openness
notion with formally étale open inclusions used for Kock manifolds. Identities
are uniform in generalized elements and parameters.

For a manifold $M$ and arbitrary objects $W_1,W_2$, pairing and projection
induce $J^k(M,W_1\times W_2)\cong J^k(M,W_1)\times_MJ^k(M,W_2)$.
For KL vector spaces the isomorphism additionally preserves the pointwise
module operations, under the product-bundle/section-jet identification.
The inverse sends $(j_1,j_2)$ to $y\mapsto(j_1(y),j_2(y))$; projection
returns $(j_1,j_2)$. These identities hold for every common parameter
object. Addition and scalar multiplication are componentwise, so the
isomorphism preserves the module operations.

## Depends on

- [k-jets](k-jet.md)
- [Kock–Lawvere vector spaces and the KL axioms for D_k(V) and D̃(m, n)](../../kock-lawvere-axiom/neighbours-and-infinitesimal-spaces/kl-axiom-scheme.md)
- [Module Obj](../../../../CategoryTheory/monoidal-categories/module-objects-in-cartesian-monoidal-categories/module-obj.md)
- [The pointwise module structure on section jets](jet-module-structure.md)
- [The jet bundle of the product bundle](jet-bundle-isomorphism.md)

## Proof depends on

## Sources

- Saunders Mac Lane and Ieke Moerdijk, *Sheaves in Geometry and Logic*,
  Springer (1992), §IV.1, generalized elements, and §IV.7, slice exponentials.
  [Source](https://doi.org/10.1007/978-1-4612-0927-0).

- Anders Kock, *Taylor series calculus for ring objects of line type*,
  Journal of Pure and Applied Algebra 12 (1978), 271–293, §1, pointwise operations on function modules.
  [Published article](https://users-math.au.dk/kock/TSCROLT.pdf).

- Exercise pointer only: Kock, [August 7, 2009 beta](https://users-math.au.dk/kock/SGM-final.pdf), Exercise 2.7.8.
  The inverse pairing/projection construction above is the argument.

# Reconstructing a periodic module from its two parity components

For the coefficient algebra $B_{2r}=\omega^{\otimes r}$, $B_{2r+1}=0$, a pair of $R$-modules $(P,Q)$ determines a graded module by

$$
M_{2r}=P\otimes_R\omega^{\otimes r},\qquad M_{2r-1}=Q\otimes_R\omega^{\otimes r}.
$$

The coefficient action is multiplication of the line powers. Restriction $M_*\mapsto(M_0,M_{-1})$ and this reconstruction are inverse up to natural isomorphism, both on objects and degree-preserving morphisms.

## Construction

For an arbitrary graded module, the component-shift isomorphisms compare it degree by degree with the reconstruction. Associativity makes these comparisons commute with the coefficient action; a morphism is determined by its degree-zero and degree-minus-one components. Conversely reconstruction returns $P,Q$ by the unit power of the line.

## Depends on

- [Invertible even coefficient algebra](invertible-even-line-coefficient-algebra.md)
- [Full graded module datum](graded-module-over-commutative-base.md)
- [Ordinary module category](../../categories-of-algebraic-structures/modules/ordinary-module-tensor-category/module-category-datum.md)

## Proof depends on

- [Component-shift isomorphisms](periodic-graded-component-shift.md)

## Sources

- C. Rezk, *The congruence criterion for power operations in Morava E-theory*, Homology, Homotopy and Applications 11(2) (2009), 327–379 — [published edition](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Examples 2.4 and §2.6, p. 333. The stated construction makes explicit this settled graded-module datum and its comparison.

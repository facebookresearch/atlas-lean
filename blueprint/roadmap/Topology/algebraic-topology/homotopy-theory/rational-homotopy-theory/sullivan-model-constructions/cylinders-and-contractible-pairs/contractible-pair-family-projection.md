# Projecting away a family of generator pairs

For every nonnegative commutative rational cochain algebra $A$, the projection $\pi:A\otimes P_J\to A$ is a quasi-isomorphism. Its augmentation kernel has a cochain contraction that anticommutes with multiplication by homogeneous degree-one elements of $A$.

The same projection, contraction and degree-one anticommutation statement holds when $A$ is integer cochain graded. The pair family remains nonnegative; each tensor element has finite support, and the coefficient-degree sign formula is unchanged.

## Proof sketch

In $P_J$ the augmentation ideal is the direct sum of the monomial subcomplexes whose first nonconstant factor is a given $j$. The differential preserves each such subcomplex. Contract that first factor by the pair formula and leave all later factors unchanged; the tensor differential signs give $dh+hd=\mathrm{id}$ on that subcomplex. Every monomial has a first nonconstant factor and finite support, so this defines a contraction on the entire ideal. On $A\otimes\ker\epsilon$, use $H(a\otimes z)=(-1)^{|a|}a\otimes h(z)$. Multiplying $a$ by a degree-one element reverses this sign, proving anticommutation. The cycle computation for a single tensor factor proves the projection assertion as well.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)

- [An algebraic family of contractible pairs](contractible-pair-family.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)

## Proof depends on

- [An explicit contraction of a generator pair](contractible-pair-contraction.md)
- [Contracting a tensor factor with its sign](tensor-factor-contraction.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 2.3 pp282–283 and Proposition 3.2 pp283–284; explicit algebraic finite-support version of the stated contractible-factor argument.

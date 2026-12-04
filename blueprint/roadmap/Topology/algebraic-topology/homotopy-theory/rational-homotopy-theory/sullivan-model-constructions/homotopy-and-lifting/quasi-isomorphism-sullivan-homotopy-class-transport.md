# Sullivan homotopy classes are invariant under quasi-isomorphism

Let $M/B$ be a positive relative ordered free extension and let $r:A'\to A$ be a quasi-isomorphism of integer-graded commutative rational cochain algebras. For $v':B\to A'$ and $v=rv'$, postcomposition is a bijection

$$
[M,A';v']_{\mathrm{Sul}}\longrightarrow[M,A;v]_{\mathrm{Sul}}.
$$

The classes use the source's cylinder homotopy relative to the displayed base maps.

## Proof sketch

Factor $r=pj$ through its mapping-path algebra. The map $p$ is a surjective quasi-isomorphism and hence gives a bijection on classes. The maps $\pi$ and $j$ give inverse maps on classes: $\pi j$ is the identity and the scaling homotopy makes $j\pi$ the identity after any source map. Projection of a mapping path gives a polynomial homotopy between $r\pi$ and $p$, fixing the base; it becomes a Sullivan homotopy. Thus $p_*=r_*\pi_*$. Both $p_*$ and $\pi_*$ are bijective, which proves the claim. All these class maps are well-defined by homotopy composition.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)
- [Sullivan homotopy relative to the base](source-cochain-algebra-homotopy.md)

## Proof depends on

- [Homotopy classes across a surjective quasi-isomorphism](surjective-quasi-isomorphism-homotopy-classes.md)
- [The mapping-path factorization of an algebra map](../polynomial-paths/cochain-algebra-mapping-path-factorization.md)
- [Scaling an algebraic mapping path](../polynomial-paths/mapping-path-scaling-homotopy.md)
- [A polynomial path gives a Sullivan homotopy](../polynomial-paths/polynomial-path-to-sullivan-homotopy.md)
- [Composition respects Sullivan homotopy](sullivan-homotopy-composition.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Corollary 3.6 p285, untwisted source specialization; source polynomial paths p283 and lifting Proposition 3.5 pp284–285.

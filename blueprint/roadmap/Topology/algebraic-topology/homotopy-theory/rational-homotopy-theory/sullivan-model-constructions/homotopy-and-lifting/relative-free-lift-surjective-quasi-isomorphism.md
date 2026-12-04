# Exact lifting across a surjective quasi-isomorphism

Let $p:E\to A$ be a degreewise surjective quasi-isomorphism of integer-graded commutative rational cochain algebras. Let $M$ be a relative ordered free extension of $B$, allowing nonnegative new generators. A map $f:M\to A$ and a base map $v:B\to E$ with $pv=f|_B$ admit a cochain-algebra lift $g:M\to E$ with $g|_B=v$ and $pg=f$.

## Proof sketch

The existing kernel-sequence criterion makes $\ker p$ acyclic. For a new generator $w$ of degree $n\geq0$, choose $a_0\in E^n$ with $p(a_0)=f(w)$. The error $c=g(dw)-da_0$ is a closed element of $(\ker p)^{n+1}$. Choose $b\in(\ker p)^n$ with $db=c$ and send $w$ to $a_0+b$. This has both required differential and projection. Extend on the free algebra and repeat in generator order. The case $n=0$ uses the same degree-one kernel cocycle and a degree-zero primitive; no negative source generator is required. Apply the free-generator mapping property to the receiving algebra’s nonnegative subalgebra, then include it into the full receiving algebra; cohomology and kernel calculations retain the full integer-graded complex.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Quasi-isomorphisms of homological complexes](../../../../../../CategoryTheory/homological-algebra/unbounded-injective-complexes/quasi-isomorphism-of-complexes.md)
- [Ordered free extensions over a cochain algebra](../cylinders-and-contractible-pairs/relative-ordered-free-extension.md)
- [The kernel complex of a cochain-algebra map](cochain-algebra-kernel-complex.md)

## Proof depends on

- [Quasi Iso g iff](../../../../../../Algebra/not-yet-classified/kernel-sequence/quasi-iso-g-iff.md)
- [Maps from a free graded-commutative algebra](../algebra-and-generators/free-graded-algebra-map-extension.md)
- [The nonnegative part of an integer-graded cochain algebra](../algebra-and-generators/nonnegative-cochain-subalgebra.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), Proposition 3.5/Corollary 3.6 pp284–285; exact-lift specialization using the existing acyclic-kernel criterion.

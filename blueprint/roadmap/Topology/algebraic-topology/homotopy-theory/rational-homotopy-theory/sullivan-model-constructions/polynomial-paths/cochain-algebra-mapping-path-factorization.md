# The mapping-path factorization of an algebra map

For a cochain-algebra map $r:A'\to A$, define

$$
E_r=\{(a',\gamma)\in A'\times A[t,dt]:r(a')=e_0(\gamma)\}.
$$

With componentwise product and differential this is an integer-graded commutative cochain algebra. Let $\pi(a',\gamma)=a'$, $p(a',\gamma)=e_1(\gamma)$ and $j(a')=(a',r(a'))$, using the constant path in the last formula. Then $\pi j=\mathrm{id}$ and $pj=r$. The projection $\pi$ is a quasi-isomorphism. If $r$ is a quasi-isomorphism, so is $p$, and $p$ is degreewise surjective.

## Proof sketch

The pullback equation is preserved by the product, unit and differential, so it defines the stated algebra. The kernel of $\pi$ is $\ker(e_0:A[t,dt]\to A)$ and is contracted;$\pi$ is split surjective, so the kernel criterion proves it is a quasi-isomorphism. On cohomology the two evaluations agree, hence $H^*(p)=H^*(r)H^*(\pi)$. To see degreewise surjectivity of $p$, a homogeneous $a\in A$ is the image of $(0,at)$. All polynomials have finite support.

## Depends on

- [Integer-graded commutative cochain algebras](../algebra-and-generators/integer-graded-commutative-cochain-algebra.md)
- [Polynomial paths in a cochain algebra](polynomial-path-cochain-algebra.md)
- [The kernel complex of a cochain-algebra map](../homotopy-and-lifting/cochain-algebra-kernel-complex.md)

## Proof depends on

- [The two polynomial endpoints on cohomology](polynomial-path-endpoint-quasi-isomorphisms.md)
- [Quasi Iso g iff](../../../../../../Algebra/not-yet-classified/kernel-sequence/quasi-iso-g-iff.md)

## Sources

- Dennis Sullivan, Infinitesimal computations in topology, Publications Mathématiques de l’IHÉS 47 (1977), 269–331 — [source edition](https://www.numdam.org/item/PMIHES_1977__47__269_0.pdf), §3 p283, polynomial path algebra; Proposition 3.5/Corollary 3.6 pp284–285, cohomological lifting; explicit pullback factorization of that argument.

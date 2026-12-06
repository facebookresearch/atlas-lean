# Cyclic Morava E-cochains are finite free

For the constant coefficient action, $C^*(BC_p;E)$ is a finite-free $E$-module of rank $p^n$, concentrated in even homotopy. With an orientation coordinate $x$,

$$E^0BC_p\cong E_0[[x]]/([p]_F(x)).$$

The quotient has basis $1,x,\ldots,x^{p^n-1}$ over $E_0$.

## Proof sketch

Let $\lambda$ be the universal complex line over $BS^1=\mathbb{CP}^{\infty}$.
Its tensor power has sphere bundle $ES^1\times_{S^1} S^1\simeq BC_p$,
where $S^1$ acts on the second factor through the $p$th-power character.
The cofiber of the sphere-bundle projection is $\operatorname{Th}(\lambda^{\otimes p})$.
The finite-projective-space cohomology and line Thom isomorphisms pass to
this union by Milnor's exact sequence: the restriction systems are
surjective, also on the Thom side by naturality. The cohomology map from
the Thom spectrum to $BS^1_+$ becomes multiplication by the Euler class
$[p]_F(x)$, after identifying the Thom degree shift using periodicity.
Multiplication is injective and Weierstrass division gives the stated
basis. The long exact cofiber sequence gives zero odd cohomology.

## Depends on

- [K-local completion of a Morava E-module](../e-modules-and-completion/morava-e-module-completion.md)
- [Complex orientation](../../../../complex-oriented-cohomology/complex-orientation.md)

## Proof depends on

- [Finite projective space in a complex oriented theory](../../../../complex-oriented-cohomology/complex-oriented-projective-space.md)
- [Thom isomorphism for complex bundles](../../../../complex-oriented-cohomology/thom-isomorphism.md)
- [Milnor exact sequence for a CW union](../../../../stable-homotopy-theory/milnor-exact-sequence.md)
- [Formal group law of a complex orientation](../../../../complex-oriented-cohomology/orientation-formal-group-law.md)
- [The distinguished Morava $p$-series quotient](morava-p-series-weierstrass-basis.md)

## Sources

- C. Rezk, [*The congruence criterion for power operations in Morava E-theory*](https://www.intlpress.com/site/pub/files/_fulltext/journals/hha/2009/0011/0002/HHA-2009-0011-0002-a016.pdf), Homology, Homotopy and Applications 11(2) (2009), 327–379, Lemma 3.11, $c=0$ case, pp. 337–338 (arXiv v2 Lemma 3.19).

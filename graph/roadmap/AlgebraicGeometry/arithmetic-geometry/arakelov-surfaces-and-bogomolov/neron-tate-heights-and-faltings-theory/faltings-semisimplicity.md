# Faltings's semisimplicity theorem for rational Tate modules

Let $A$ be an abelian variety over a number field $K$, let $\bar K$ be an algebraic closure of $K$
and let $\ell$ be any prime. Put $G_K = \operatorname{Gal}(\bar K/K)$. The continuous
[rational Tate representation](tate-representations-of-abelian-varieties.md) of $G_K$ on
$V_\ell A$ is semisimple over $\mathbb Q_\ell$: it is a direct sum of irreducible
$\mathbb Q_\ell$-representations of $G_K$. The sum may be empty when $A=0$.

## Depends on

- [Tate representations of abelian varieties over number fields](tate-representations-of-abelian-varieties.md)
- [Decomposition of a semisimple module into simple modules](../../../../Algebra/modules/simple-and-semisimple-modules/decomposition.md), applied to modules over the group algebra $\mathbb Q_\ell[G_K]$

## Proof depends on

- [Faltings's finiteness theorem](faltings-finiteness-of-bounded-height-abelian-varieties.md), specifically the finiteness of $K$-isomorphism classes in a $K$-isogeny class
- [Raynaud's height estimate](../../../abelian-varieties/stable-faltings-height/raynaud-isogeny-estimate/isogeny-height-estimate.md), for the height comparison in the finiteness step
- [Zarhin's trick](../../../abelian-varieties/rigidity-line-bundles-and-duality/zarhin-trick.md), for passing to principally polarized products
- [Poincaré's complete reducibility theorem](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md), for the decomposition up to isogeny over $K$
- [Homomorphisms of abelian varieties and their action on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md)

## Expansion

For a $G_K$-stable subspace $W$ of $V_\ell A$, distinguish three statements: the construction
of quotients of $A$ from the reductions of $W \cap T_\ell A$ modulo $\ell^n$, the existence of
an element of $\operatorname{End}_K(A) \otimes_{\mathbb Z} \mathbb Q_\ell$ with image $W$,
and the existence of a projector onto $W$ in that algebra.

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), item 1 and the expansion on Tate's reduction.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).

# Faltings's integral Tate isomorphism

Let $A$ and $B$ be abelian varieties over a number field $K$, let $\bar K$ be an algebraic closure
of $K$, and let $\ell$ be a prime. Put $G_K = \operatorname{Gal}(\bar K/K)$. Write
$\operatorname{Hom}_K(A,B)$ for the group of homomorphisms of abelian varieties defined over $K$.
For $f$ in this group, $T_\ell f$ sends a compatible sequence $(P_n)_n$ of torsion points to
$(f(P_n))_n$. The map

$$\operatorname{Hom}_K(A,B) \otimes_{\mathbb Z} \mathbb Z_\ell
  \longrightarrow \operatorname{Hom}_{\mathbb Z_\ell[G_K]}(T_\ell A,T_\ell B),
  \qquad f \otimes c \longmapsto c\,T_\ell f$$

is an isomorphism of $\mathbb Z_\ell$-modules. The target consists of all $\mathbb Z_\ell$-linear
maps commuting with $G_K$. Extending scalars to $\mathbb Q_\ell$ gives the
[rational Tate isomorphism](faltings-rational-tate-isomorphism.md).

## Depends on

- [Tate representations of abelian varieties over number fields](tate-representations-of-abelian-varieties.md)
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for the group of $K$-homomorphisms
- [Action of homomorphisms on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md), for $T_\ell f$

## Proof depends on

- [Faltings's rational Tate isomorphism](faltings-rational-tate-isomorphism.md), for surjectivity after inverting $\ell$
- [Injectivity and torsion-free cokernel of the ℓ-adic map on homomorphisms](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/l-adic-homomorphisms-and-tate-modules.md), for injectivity and saturation in the space of all integral linear maps
- [Isogenies of abelian schemes](../../../abelian-varieties/isogenies-of-abelian-schemes.md), item 3, for the torsion counts
- [Rank of the Tate module from torsion counts](../../../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/finite-free-finrank-eq-of-nat-card-torsi.md), for finite free lattices and clearing denominators

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), item 2, integral form.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).

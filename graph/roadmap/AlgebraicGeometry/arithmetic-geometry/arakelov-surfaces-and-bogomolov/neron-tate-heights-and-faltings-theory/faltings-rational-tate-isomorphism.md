# Faltings's rational Tate isomorphism

Let $A$ and $B$ be abelian varieties over a number field $K$, let $\bar K$ be an algebraic
closure of $K$, and let $\ell$ be a prime. Write $G_K = \operatorname{Gal}(\bar K/K)$ and
$\operatorname{Hom}_K(A,B)$ for the group of homomorphisms of abelian varieties over $K$.
For such a homomorphism $f$, let $V_\ell f$ be the map induced on rational Tate modules by
applying $f$ to torsion points and extending scalars. Then the map

$$\operatorname{Hom}_K(A,B) \otimes_{\mathbb Z} \mathbb Q_\ell
  \longrightarrow \operatorname{Hom}_{\mathbb Q_\ell[G_K]}(V_\ell A,V_\ell B),
  \qquad f \otimes c \longmapsto c\,V_\ell f$$

is an isomorphism of $\mathbb Q_\ell$-vector spaces. The target consists of all
$\mathbb Q_\ell$-linear maps commuting with $G_K$.

## Depends on

- [Tate representations of abelian varieties over number fields](tate-representations-of-abelian-varieties.md)
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for the group of $K$-homomorphisms
- [Action of homomorphisms on Tate modules](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/homomorphisms-of-abelian-varieties-and-tate-modules.md), for the map before extending scalars

## Proof depends on

- [Injectivity of the ℓ-adic map on homomorphisms](../../../grothendieck-topologies/etale-cohomology-of-abelian-varieties/homomorphisms-and-tate-modules/l-adic-homomorphisms-and-tate-modules.md), for injectivity after inverting $\ell$
- [Stable-subspace step of Faltings's semisimplicity theorem](faltings-semisimplicity.md), applied to $A \times B$; the semisimplicity conclusion alone does not furnish an algebraic endomorphism
- [Faltings's finiteness theorem](faltings-finiteness-of-bounded-height-abelian-varieties.md), specifically the finiteness statement for the $K$-isogeny class of $A \times B$
- [Poincaré's complete reducibility theorem](../../../abelian-varieties/gaudron-r-mond-isogeny-estimate/complete-reducibility/poincare-reducibility.md), for the endomorphism algebra up to isogeny

## Expansion

For a $G_K$-equivariant map $V_\ell A \to V_\ell B$, state the
[stable-subspace step](faltings-semisimplicity.md#expansion) for its graph in $V_\ell(A \times B)$.
State separately that the projection onto this graph along $V_\ell B$ belongs to the
scalar-extended endomorphism algebra and that its block from $V_\ell A$ to $V_\ell B$ is the given map.

## Sources

- [ATLAS, *Faltings's isogeny theorem for abelian varieties*](README.md#sources), item 2, rational form.
- Gerd Faltings, *Endlichkeitssätze für abelsche Varietäten über Zahlkörpern*, Inventiones Mathematicae
  73 (1983), 349–366, Satz 3 and Satz 4 (not read; unverified).
- Gerd Faltings and Gisbert Wüstholz (eds.), *Rational Points*, 3rd ed., Aspects of Mathematics E6,
  Vieweg, 1992, Chapter V (not read; unverified).

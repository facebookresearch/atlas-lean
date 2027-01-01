# The differential and the kernel of a surjective homomorphism of complex abelian varieties

Let $\alpha \colon B \to B'$ be a surjective [homomorphism](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md) of
[abelian varieties](../../../abelian-varieties/abelian-schemes/abelian-scheme.md) over $\mathbb{C}$, with tangent spaces $Y_B$, $Y_{B'}$ at the origin and
differential $d\alpha \colon Y_B \to Y_{B'}$ at the origin, as in
[holomorphic $1$-forms and tangent spaces](../forms-and-differentials-at-the-origin.md). Then:

1. $d\alpha$ is surjective if and only if the kernel $\mathrm{Ker}(\alpha)$ is smooth;
2. $\mathrm{Ker}(\alpha)$ is smooth, as is every algebraic group over a field of characteristic zero.

Together the two items give a proof that $d\alpha$ is surjective that does not use the exponential map, unlike the one on
[Differentials and pullbacks of surjective homomorphisms](../surjections-and-pullback.md).

## Depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $\mathbb{C}$
- [Homomorphisms of abelian schemes and commutativity](../../../abelian-varieties/homomorphisms-of-abelian-schemes.md), for homomorphisms
- [Holomorphic $1$-forms and tangent space of a complex abelian variety](../forms-and-differentials-at-the-origin.md),
  for $d\alpha$

## Proof depends on

- [Abelian scheme](../../../abelian-varieties/abelian-schemes/abelian-scheme.md), for $B$ and $B'$ as group varieties, to which the criterion of
  item 1 applies
- [Group schemes in characteristic zero are smooth](../../../schemes-and-morphisms/group-schemes-and-hopf-algebras/smooth-group-schemes/smooth-of-grp-obj-of-char-zero.md), for item 2

## Expansion

This node is still to be broken down. A good expansion states and links:

- the criterion for a surjective homomorphism $\varphi \colon G \to H$ of group varieties: $(d\varphi)_e$ is surjective if
  and only if the kernel of $\varphi$ is smooth, if and only if $\varphi$ is smooth (Milne, *Algebraic Groups*,
  Proposition 1.63, whose proof compares $\dim G = \dim \mathrm{Ker}(\varphi) + \dim H$ with the exact sequence of tangent
  spaces of the kernel, $G$ and $H$);
- Cartier's theorem in the form that every algebraic group over a field of characteristic zero is smooth (Milne,
  *Algebraic Groups*, Corollary 8.39), applied to $\mathrm{Ker}(\alpha)$;
- the identification of the tangent space of the variety $B$ at $0$ with the holomorphic tangent space of $B(\mathbb{C})$,
  for which $d\alpha$ is the differential of the holomorphic map $\alpha$.

## Sources

- Shimura (1973), as cited on the page on [weight-two cusp forms as holomorphic $1$-forms](../cusp-forms-as-one-forms-on-the-modular-jacobian.md):
  §1, p. 525 (not read; unverified), for the maps $d\alpha$ and $\delta\alpha$, and for (1.1).
- J. S. Milne, *Algebraic Groups: The theory of group schemes of finite type over a field*, Cambridge Studies in
  Advanced Mathematics 170, Cambridge University Press, 2017; author's version
  <https://www.jmilne.org/math/Books/iAG2017.pdf>, page numbers of that version: Proposition 1.63, p. 25, for item 1 (for a
  surjective homomorphism $\varphi \colon G \to H$ of group varieties, the map $(d\varphi)_e$ on tangent spaces is
  surjective if and only if the kernel of $\varphi$ is smooth, if and only if $\varphi$ is smooth); Corollary 8.39, p. 158,
  for item 2 (every algebraic group over a field of characteristic zero is smooth).

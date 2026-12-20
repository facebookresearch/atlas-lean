# A polarization is the pullback of a principal polarization by an isogeny

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over an
algebraically closed field, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md). There are an
[isogeny](../../isogenies-of-abelian-schemes.md) $f \colon A \to B$ and a principal polarization $M$
on $B$ with $L = f^* M$ and $\deg f = h^0(A, L)$.

This is Lemme 3.5 of Gaudron and Rémond, a classical lemma; its proof is the quotient of $A$ by a
Lagrangian subgroup of $K(L)$, after Mumford.

## Expansion

This node is still to be broken down. A good expansion states and links:

- the existence of a Lagrangian subgroup of $K(L)$, maximal isotropic for the commutator pairing of
  the theta group of $L$, of order $h^0(A, L)$;
- the descent of $L$ along the quotient by such a subgroup to a principal polarization $M$, the
  descent criterion for polarizations of [line bundles on abelian
  varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), item 4;
- $\deg \varphi_L = h^0(A, L)^2$ (the same page, items 2 and 3), which gives $\deg f = h^0(A, L)$.

## Depends on

- [Abelian scheme](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties
- [Polarization](../../rigidity-line-bundles-and-duality/polarization.md), for polarizations and principal polarizations
- [Isogenies of abelian schemes](../../isogenies-of-abelian-schemes.md), for isogenies and their
  degree

## Proof depends on

- [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md), for Riemann–Roch,
  $\deg \varphi_L = h^0(A, L)^2$ and the descent of polarizations
- [Theorem of the cube, theorem of the square and the seesaw principle](../../rigidity-line-bundles-and-duality/theorem-of-the-cube.md),
  for the group $K(L)$

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Lemme 3.5 and its proof, p. 10.

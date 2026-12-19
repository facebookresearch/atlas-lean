# A polarization is the pullback of a principal polarization by an isogeny

Let $(A, L)$ be a polarized
[abelian variety](../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over an
algebraically closed field, with $L$ a [polarization](../../rigidity-line-bundles-and-duality/polarization.md). There are an
[isogeny](../../isogenies-of-abelian-schemes.md) $f \colon A \to B$ and a principal polarization $M$
on $B$ with $L = f^* M$ and $\deg f = h^0(A, L)$.

This is Lemme 3.5 of Gaudron and Rémond, a classical lemma; its proof is the quotient of $A$ by a
Lagrangian subgroup of $K(L)$, after Mumford.

## Expansion


The [Lagrangian subgroup of the polarization kernel](lagrangian-subgroup-of-polarization-kernel.md) gives the quotient used in the proof and records its degree $h^0(A,L)$. To complete the expansion, apply the descent criterion in [Line bundles on abelian varieties](../../rigidity-line-bundles-and-duality/line-bundles-on-abelian-varieties.md) to this quotient and spell out why the descended line bundle defines a principal polarization.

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
- [A Lagrangian subgroup of the polarization kernel](lagrangian-subgroup-of-polarization-kernel.md), for the choice of subgroup and the degree of the quotient isogeny

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>; read in the version arXiv:1105.1230 (version 1), <https://arxiv.org/abs/1105.1230v1>:
  Lemme 3.5 and its proof, p. 10.

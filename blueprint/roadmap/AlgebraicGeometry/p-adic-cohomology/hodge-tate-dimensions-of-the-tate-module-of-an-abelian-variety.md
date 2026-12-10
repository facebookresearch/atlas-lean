# Hodge–Tate dimensions of the Tate module of an abelian variety

Let $K$ be a finite extension of $\mathbb{Q}_p$, $\bar K$ an algebraic closure of $K$,
$G = \operatorname{Gal}(\bar K/K)$ and $C$ the completion of $\bar K$, to which the action of $G$ extends by
continuity. Let $T = \varprojlim_n \mu_{p^n}(\bar K)$ and $C(1) = C \otimes_{\mathbb{Z}_p} T$. Let $X$ be an
abelian variety of dimension $d$ over $K$ and
$T_p(X) = \operatorname{Hom}_{\mathbb{Z}}(\mathbb{Q}_p/\mathbb{Z}_p, X(\bar K))$ its Tate module. Then the
$K$-vector spaces $\operatorname{Hom}_{\mathbb{Z}_p[G]}(T_p(X), C(1))$ and
$\operatorname{Hom}_{\mathbb{Z}_p[G]}(T_p(X), C)$ of $G$-equivariant $\mathbb{Z}_p$-linear maps both have
dimension $d$.

## Depends on

- [Abelian scheme](../abelian-varieties/abelian-schemes/abelian-scheme.md), for abelian varieties over $K$
- [Tate modules of abelian groups](../../NumberTheory/algebraic-number-theory/galois-representations/tate-modules/tate-module.md),
  for $T_p(X)$
- [Cyclotomic character and Tate twists](../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character-and-tate-twists.md),
  for $T$ and the twist $C(1)$

## Proof depends on

- [Global differentials of an abelian variety embed into the Hodge–Tate periods of its Tate module](injection-of-differentials-into-hodge-tate-periods.md),
  applied to $X$ and to its dual $X'$, for the lower bounds $d$ on both dimensions
- [Dual abelian variety](../abelian-varieties/dual-abelian-variety.md), for $X'$ of dimension $d$ and the
  Cartier duality of $X'[p^n]$ and $X[p^n]$, through which $T_p(X)$ is identified with
  $\operatorname{Hom}_{\mathbb{Z}_p}(T_p(X'), \mathbb{Z}_p(1))$
- [De Rham cohomology of abelian schemes](../abelian-varieties/deformations-and-p-divisible-groups/de-rham-cohomology-of-abelian-schemes.md),
  its item 2 over $R = K$, for $\dim_K H^0(X, \Omega^1_X) = d$
- [Points of order dividing n over a separably closed field](../abelian-varieties/isogenies-over-a-field/points-of-order-dividing-n-over-a-separably-closed-field.md),
  for $T_p(X)$ free of rank $2d$
- [`Σᵢ hᵢ ≤ dim_{ℚ_p} V`](../../NumberTheory/algebraic-number-theory/galois-representations/p-adic-hodge-theory/finsum-hodge-tate-number-le.md),
  for the bound on the sum of the two dimensions

## Remarks

The source's claims beyond the statement above. Fontaine, p. 388: "Théorème 2 (Tate, Raynaud). Soit X une
variété abélienne sur K. Il existe des applications K-linéaires bijectives, canoniques et fonctorielles en X
`ρ¹_X : H¹(X, O_X) → Hom_{Z_p[G]}(T_p(X), C)`, `ρ⁰_X : H⁰(X, Ω_X) → Hom_{Z_p[G]}(T_p(X), C(1))`."

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409, scan at the Göttinger Digitalisierungszentrum,
  <https://gdz.p.sub.uni-goettingen.de/en/id/PPN356556735_0065>: Théorème 2 and its deduction from
  Théorème 2′, 3.1–3.2, p. 388 ("Soit d la dimension de X. […] chacune de ces dimensions est égale à d et
  ρ⁰_X est un isomorphisme"), with 0.1, p. 379 ($K$, $\bar K$, $C$, $G$, $T$ and $M(i)$), §1.1, p. 381, §3,
  p. 387, and $T_p(X)$ at 3.1, p. 388. Fontaine's $K$ is any complete discretely valued field of
  characteristic $0$ with perfect residue field of characteristic $p$; this page states the case of a finite
  extension of $\mathbb{Q}_p$.

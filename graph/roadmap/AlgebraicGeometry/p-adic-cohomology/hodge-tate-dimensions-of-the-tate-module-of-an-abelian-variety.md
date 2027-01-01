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
- [Cyclotomic character and Tate twists](../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md),
  for $T$ and the twist $C(1)$

## Proof depends on

- [Global differentials of an abelian variety embed into the Hodge–Tate periods of its Tate module](injection-of-differentials-into-hodge-tate-periods.md),
  applied to $X$ and to its dual $X'$, for the lower bounds $d$ on both dimensions
- [Dual abelian variety](../abelian-varieties/rigidity-line-bundles-and-duality/dual-abelian-variety.md), for $X'$ of dimension $d$ and the
  Cartier duality of $X'[p^n]$ and $X[p^n]$, through which $T_p(X)$ is identified with
  $\operatorname{Hom}_{\mathbb{Z}_p}(T_p(X'), \mathbb{Z}_p(1))$
- [De Rham cohomology of abelian schemes](../abelian-varieties/deformations-and-p-divisible-groups/de-rham-cohomology-of-abelian-schemes.md),
  its item 2 over $R = K$, for $\dim_K H^0(X, \Omega^1_X) = d$
- [Points of order dividing n over a separably closed field](../abelian-varieties/rigidity-line-bundles-and-duality/isogenies-over-a-field/points-of-order-dividing-n-over-a-separably-closed-field.md),
  for $T_p(X)$ free of rank $2d$
- [$\sum_i h_i \le \dim_{\mathbb{Q}_p} V$](../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/finsum-hodge-tate-number-le.md),
  for the bound on the sum of the two dimensions

## Sources

- J.-M. Fontaine, *Formes différentielles et modules de Tate des variétés abéliennes sur les corps locaux*,
  Invent. Math. 65 (1982), 379–409:
  Théorème 2, Théorème 2′ and 3.1–3.2, p. 388; 0.1, p. 379; §1.1, p. 381; §3, p. 387 (not read; unverified).

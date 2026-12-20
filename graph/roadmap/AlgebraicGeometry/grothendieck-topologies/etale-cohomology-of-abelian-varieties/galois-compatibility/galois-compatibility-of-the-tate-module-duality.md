# Galois compatibility of the duality between ℓ-adic H¹ and the Tate module

Let $A$ be an [abelian variety](../../../abelian-varieties/abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over a field $k$, $K$ a separable closure of
$k$, $\ell$ a prime different from the characteristic of $k$, $A_K = A \times_k \operatorname{Spec} K$,
and let

$$\varphi \colon H^1(A_{K, \mathrm{et}}, \mathbb{Z}_\ell) \xrightarrow{\ \sim\ } \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, \mathbb{Z}_\ell)$$

be the isomorphism of
[The ℓ-adic first cohomology of an abelian variety is the dual of its Tate module](../l-adic-first-cohomology-and-the-tate-module.md)
for $A_K$, with $T_\ell A = \varprojlim_m A_{\ell^m}(K)$. An automorphism $\sigma$ of $K$ over $k$ acts
on each $H^1(A_{K, \mathrm{et}}, \mathbb{Z}/\ell^m\mathbb{Z})$, hence on their limit, by inverse image
along the automorphism $\mathrm{id}_A \times \operatorname{Spec} \sigma$ of the scheme $A_K$, and on
$A(K)$, hence on $T_\ell A$, by $P \mapsto P \circ \operatorname{Spec} \sigma$, which applies $\sigma$ to
coordinates. Then $\varphi(\sigma x)(\sigma t) = \varphi(x)(t)$ for every $\sigma$, every
$x \in H^1(A_{K, \mathrm{et}}, \mathbb{Z}_\ell)$ and every $t \in T_\ell A$.

This is the degree-one case of Milne's Remark 12.5, which states that the isomorphism
$\bigwedge^* \operatorname{Hom}(T_\ell A, \mathbb{Z}_\ell) \to H^*(A_{k^{\mathrm{sep}}}, \mathbb{Z}_\ell)$
is compatible with the natural actions of $\operatorname{Gal}(k^{\mathrm{sep}}/k)$.

Fix $m \ge 1$, put $n = \ell^m$, and write $\alpha = \mathrm{id}_A \times \operatorname{Spec} \sigma$,
$s$ for the action of $\sigma$ on $A_n(K)$, and $c_n \in H^1(A_{K, \mathrm{et}}, A_n(K))$ for the class
of the torsor given by multiplication by $n$. The injective map
$\iota_m \colon \operatorname{Hom}(A_n(K), \mathbb{Z}/n\mathbb{Z}) \to H^1(A_{K, \mathrm{et}}, \mathbb{Z}/n\mathbb{Z})$,
$f \mapsto f \circ \rho_n$, of
[First étale cohomology of an abelian variety with finite coefficients](../first-etale-cohomology-with-finite-coefficients.md)
is $f \mapsto f_*(c_n)$
([The finite-level duality through the torsor of multiplication by n](finite-level-duality-through-torsors.md)).
Inverse image along $\alpha$ commutes with the maps $f_*$ on coefficients
([Pullback of étale cohomology along a morphism of schemes](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/pullback-of-etale-cohomology.md)),
and $\alpha^*(c_n) = (s^{-1})_*(c_n)$
([Galois conjugation of the covering given by multiplication by n](galois-conjugation-of-multiplication-by-n.md),
item 2). Hence

$$\sigma \bigl(\iota_m(f)\bigr) = f_*\bigl((s^{-1})_*(c_n)\bigr) = (f \circ s^{-1})_*(c_n) = \iota_m(f \circ s^{-1}),$$

so at each level $\sigma$ acts on the source of $\iota_m$ by $f \mapsto f \circ s^{-1}$. The maps
$\iota_m$ are compatible with the transition maps
([First étale cohomology of an abelian variety with finite coefficients](../first-etale-cohomology-with-finite-coefficients.md)),
the action of $\sigma$ commutes with multiplication by $\ell$ on $A(K)$, and $\varphi$ is the inverse
of the limit $\iota$ of the $\iota_m$, through the identification of
$\operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, \mathbb{Z}_\ell)$ with
$\varprojlim_m \operatorname{Hom}(A_{\ell^m}(K), \mathbb{Z}/\ell^m\mathbb{Z})$
([The ℓ-adic first cohomology of an abelian variety is the dual of its Tate module](../l-adic-first-cohomology-and-the-tate-module.md)).
So $\sigma \iota(\psi) = \iota(\psi \circ \sigma^{-1})$ for every
$\psi \in \operatorname{Hom}_{\mathbb{Z}_\ell}(T_\ell A, \mathbb{Z}_\ell)$, that is,
$\varphi(\sigma x)(t) = \varphi(x)(\sigma^{-1} t)$ for $t \in T_\ell A$, which is the statement.

## Depends on

- [The ℓ-adic first cohomology of an abelian variety is the dual of its Tate module](../l-adic-first-cohomology-and-the-tate-module.md),
  for the isomorphism $\varphi$
- [Galois Scheme Operator](../../l-adic-cohomology/geometric-adic-galois-operators/galois-scheme-operator.md),
  for the automorphism $\mathrm{id}_A \times \operatorname{Spec} \sigma$ of $A_K$
- [Map](../../../../Algebra/not-yet-classified/tate-module/map.md), for the map of Tate modules induced
  by the action of $\sigma$ on $A(K)$

## Proof depends on

- [The finite-level duality through the torsor of multiplication by n](finite-level-duality-through-torsors.md),
  for $\iota_m$ as $f \mapsto f_*(c_n)$
- [Galois conjugation of the covering given by multiplication by n](galois-conjugation-of-multiplication-by-n.md),
  for $\alpha^*(c_n) = (s^{-1})_*(c_n)$ (its item 2)
- [Pullback of étale cohomology along a morphism of schemes](../../etale-site-and-fundamental-group/etale-fundamental-group/torsors-and-first-etale-cohomology/pullback-of-etale-cohomology.md),
  for the compatibility of inverse images with the maps on coefficients
- [First étale cohomology of an abelian variety with finite coefficients](../first-etale-cohomology-with-finite-coefficients.md),
  for the maps $\iota_m$ and their compatibility with the transition maps
- [The ℓ-adic first cohomology of an abelian variety is the dual of its Tate module](../l-adic-first-cohomology-and-the-tate-module.md),
  for $\varphi$ as the inverse of the limit of the maps $\iota_m$
- [The étale fundamental group and first étale cohomology with finite coefficients](../../etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for the identification of $H^1$ with homomorphisms from $\pi_1$, through which the maps $\iota_m$
  are defined (its item 2)
- [Multiplication by n as a Galois covering](../multiplication-by-n-as-a-galois-covering.md), for the
  coverings given by multiplication by $\ell^m$, with their translations, and the classes
  $f \circ \rho_{\ell^m}$ (its items 1, 2 and 4)

## Sources

- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008), <https://www.jmilne.org/math/CourseNotes/AV.pdf>: Chapter I, §12, the paragraph after Theorem 12.1, p. 55; Remark 12.5, p. 56.

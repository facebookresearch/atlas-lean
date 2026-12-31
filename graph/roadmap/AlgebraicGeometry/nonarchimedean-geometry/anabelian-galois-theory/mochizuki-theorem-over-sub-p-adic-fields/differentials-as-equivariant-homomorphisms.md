# Differentials on a $p$-adic curve as Galois-equivariant homomorphisms to $C(1)$

Let $K$, $G_K$ and $C$ be as in the
[degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md): $K$ is a
$p$-adic field and $C$ the completion of an algebraic closure. Let $X$ be a smooth proper geometrically connected curve
over $K$, let $\Pi_X^{(p)}$ be its [geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md),
and let $\operatorname{Hom}_{G_K}(\Delta_X^{(p)}, C(1))$ be the $K$-vector space of continuous homomorphisms
$h \colon \Delta_X^{(p)} \to C(1)$ with

$$h(\gamma \delta \gamma^{-1}) = \gamma \cdot h(\delta) \qquad (\gamma \in \Pi_X^{(p)},\ \delta \in \Delta_X^{(p)}),$$

where $\gamma$ acts on $C(1)$ through its image in $G_K$.

**Theorem.** There is an isomorphism of $K$-vector spaces

$$\theta_X \colon H^0(X, \Omega^1_{X/K}) \xrightarrow{\;\sim\;} \operatorname{Hom}_{G_K}(\Delta_X^{(p)}, C(1)),$$

natural in $X$: if $f \colon X' \to X$ is a dominant $K$-morphism between such curves, then
$\theta_{X'}(f^* \omega) = \theta_X(\omega) \circ f_*$ for every $\omega$, where
$f_* \colon \Delta_{X'}^{(p)} \to \Delta_X^{(p)}$ is induced by $f$; the choice of $f_*$ up to conjugation by
$\Delta_X^{(p)}$ does not matter.

Consequently every continuous homomorphism $\varphi \colon \Pi_{X'} \to \Pi_X^{(p)}$ over $G_K$ with open
image, geometric or not, induces a $K$-linear map

$$\varphi^* \colon H^0(X, \Omega^1_{X/K}) \to H^0(X', \Omega^1_{X'/K}), \qquad \theta_{X'}(\varphi^* \omega) = \theta_X(\omega) \circ \varphi,$$

which is injective, and which is $f^*$ when $\varphi$ is induced by $f$.

## Depends on

- [Geometrically pro-$p$ étale fundamental group](geometrically-pro-p-fundamental-group.md)
- [The degree-one Hodge–Tate extension of a smooth proper curve](the-degree-one-hodgetate-extension-of-a-smooth-proper-curve.md), for the setting
- [Cyclotomic character and Tate twists](../../../../NumberTheory/algebraic-number-theory/galois-representations/cyclotomic-character/exists-cyclotomic-character-tate-twists.md), for $C(1)$

## Proof depends on

- [Unique natural splitting of the two curve weights](unique-natural-splitting-of-the-two-curve-weights.md)
- [Tate–Sen theorem on the Galois cohomology of C(i)](../../../../NumberTheory/algebraic-number-theory/galois-representations/fontaine-period-rings/p-adic-hodge-theory/tate-sen-theorem.md),
  for $C^{G_K} = K$ and $C(1)^{G_K} = 0$, which leave the differentials as the invariants of the decomposition
  twisted by $C(1)$
- [The étale fundamental group and first étale cohomology with finite coefficients](../../../grothendieck-topologies/etale-site-and-fundamental-group/etale-fundamental-group/etale-fundamental-group-and-first-cohomology.md),
  for $H^1_{\mathrm{\acute{e}t}}(X_{\overline{K}}, \mathbb{Z}/p^n\mathbb{Z})$ as the group of continuous homomorphisms from
  $\Delta_X^{(p)}$ to $\mathbb{Z}/p^n\mathbb{Z}$
- [Étale fundamental group of a curve over an algebraically closed field of characteristic zero](fundamental-group-of-a-curve-in-characteristic-zero.md),
  for the finite generation of $\Delta_X^{(p)}$, which gives $\operatorname{Hom}(\Delta_X^{(p)}, C(1)) = C(1) \otimes_{\mathbb{Z}_p} \operatorname{Hom}(\Delta_X^{(p)}, \mathbb{Z}_p)$

## Expansion

A good expansion starts by comparing the statement with the places in the sources below. The first source speaks of étale cohomology and not of the fundamental group; the second
gives the step for the fundamental group in outline, for surjective homomorphisms. It then has pages for

- the equivariant homomorphisms $\Delta_X^{(p)} \to C(1)$ as the invariants of $C(1) \otimes_{\mathbb{Q}_p} H^1_{\mathrm{\acute{e}t}}(X_{\overline{K}}, \mathbb{Q}_p)$;
- the isomorphism $\theta_X$ with its naturality;
- the map $\varphi^*$ and its injectivity.

## Sources

- Olivier Brinon and Brian Conrad, *CMI summer school notes on p-adic Hodge theory* (preliminary version,
  2009), <https://math.stanford.edu/~conrad/papers/notes.pdf>: Theorem 2.2.3, p. 13, and the
  paragraph before Example 2.3.3 (recovery of the Hodge cohomology of a smooth proper scheme from the invariants of
  the twists of its étale cohomology).
- Shinichi Mochizuki, *The local pro-$p$ anabelian geometry of curves*, Inventiones Mathematicae 138
  (1999), 319–423 ([doi:10.1007/s002220050381](https://doi.org/10.1007/s002220050381)), Introduction, the outline of the proof of the
  technical result $(*)_{\mathrm{tech}}$, in the reduction of $(*)_{\mathrm{prop}}$ to the preservation of relations, before its four steps, for proper curves: the
  differentials as the Galois invariants of the first étale cohomology, twisted by $C(1)$ and computed from the geometric pro-$p$ fundamental group, and the
  injective $K$-linear map on differentials that a continuous surjective homomorphism over $G_K$ gives (not read; unverified).
- The details of the form with homomorphisms on the fundamental group, and the injectivity for homomorphisms whose image is only open, are derived here.

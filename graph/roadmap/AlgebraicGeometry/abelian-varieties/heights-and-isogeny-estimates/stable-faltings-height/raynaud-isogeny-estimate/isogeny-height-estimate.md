# Raynaud's estimate for the Faltings height under isogeny

Let $k$ be a number field and $A$, $A'$, $A_1$, $A_2$
[abelian varieties](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md) over $k$, and let
$h_F$ be the [stable Faltings height](../faltings-height.md).

1. If $\varphi \colon A \to A'$ is an [isogeny](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), then

    $$\lvert h_F(A') - h_F(A) \rvert \le \frac{1}{2} \log \deg \varphi.$$

2. $h_F(A_1 \times A_2) = h_F(A_1) + h_F(A_2)$.
3. $h_F(\widehat A) = h_F(A)$ for the [dual abelian variety](../../../dual-abelian-variety.md) $\widehat
   A$.

Gaudron and Rémond state these for their height $h(A) = h_F(A) + \frac{g}{2} \log \pi$, $g = \dim A$,
and note that the estimate holds whatever the normalization; the three statements pass from $h$ to
$h_F$ because isogenous abelian varieties, and an abelian variety and its dual, have the same
dimension, and dimensions add in products. In the isogeny estimate they give $h_F(Z(A)) = 8 h_F(A)$
for $Z(A) = (A \times \widehat A)^4$, bound the heights of the abelian varieties isogenous to $A$ that
enter the proof, and, in the last step, give $h_F(A') \le h_F(A) + \frac{1}{2} \log Q$ when an
isogeny $A \to A'$ of degree at most $Q$ exists.

Raynaud proves 1 and 3 for the degrees $\deg(\omega_{\mathcal{A}})$ of the Néron models over $k$, and
they pass to $h_F$ as follows. By the [semistable reduction
theorem](../../../semistable-reduction-theorem.md) there is a finite extension $L/k$ over which $A$ and
$A'$ (or $A$ and $\widehat A$) both have semistable reduction at every finite place; the base change
$\varphi_L$ has the same degree, and $\widehat{A}_L$ is the dual of $A_L$. Over $L$ the
[degree formula](degree-formula-for-an-isogeny.md) gives $h_F = \deg(\omega_{\mathcal{A}}) /
[L : \mathbb{Q}]$ for each of them, and the stable height does not depend on $L$ ([invariance under
finite extension](../faltings-height-field-base-change.md)). Then
[Raynaud's bound for the degree](isogeny-degree-bound.md), item 1, divided by $[L : \mathbb{Q}]$,
gives 1, and the [duality invariance of the degree](duality-invariance-of-the-degree.md) gives 3.
Item 2 is the [height of a product](faltings-height-of-a-product.md).

## Depends on

- [Stable Faltings height](../faltings-height.md)
- [Isogenies of abelian schemes](../../../isogenies-and-quotients/isogenies-of-abelian-schemes.md), for isogenies and their degree
- [Dual abelian variety](../../../dual-abelian-variety.md)
- [Abelian scheme](../../../abelian-schemes/abelian-schemes-and-relative-poincare-families/abelian-scheme.md), for abelian
  varieties

## Proof depends on

- [Raynaud's bound for the degree under isogeny](isogeny-degree-bound.md), item 1, for 1
- [Duality invariance of the degree of an abelian variety](duality-invariance-of-the-degree.md), for 3
- [Faltings height of a product of abelian varieties](faltings-height-of-a-product.md), for 2
- [Degree formula for an isogeny](degree-formula-for-an-isogeny.md), item 2, for $h_F =
  \deg(\omega_{\mathcal{A}}) / [L : \mathbb{Q}]$ under semistable reduction
- [Semistable reduction theorem for abelian varieties](../../../semistable-reduction-theorem.md), for a
  field $L$ over which both abelian varieties have semistable reduction
- [Base change of an abelian variety along a field extension](../field-base-change.md), for $A_L$,
  $A'_L$ and $\varphi_L$
- [The stable Faltings height is invariant under finite
  extension](../faltings-height-field-base-change.md)

## Sources

- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math.
  Helv. 89 (2014), 343–403, <https://doi.org/10.4171/CMH/322>: §2.3, pp. 351–352 (the estimate of
  Raynaud, with the additivity on products and the invariance under duality, for every
  normalization).
- É. Gaudron and G. Rémond, *Polarisations et isogénies*, Duke Math. J. 163 (2014), 2057–2108,
  <https://doi.org/10.1215/00127094-2782528>: the proof of Proposition 8.2, p. 2096, and Lemme 9.4,
  pp. 2100–2101, where it is applied.
- M. Raynaud, *Hauteurs et isogénies*, in *Séminaire sur les pinceaux arithmétiques : la conjecture
  de Mordell*, Exposé VII, Astérisque 127 (1985), 199–234,
  <http://www.numdam.org/item/AST_1985__127__199_0/>: Introduction, p. 199 (the height
  $\operatorname{ht}(A_K) = \deg(\omega_A) / [K:\mathbb{Q}]$ for a semistable Néron model);
  Corollaire 2.1.3 (invariance under duality) and Corollaire 2.1.4 (the bound under isogeny), p. 207,
  with their proofs, pp. 207–208.

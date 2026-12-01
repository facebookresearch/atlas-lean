# Flatness and étaleness criteria for homomorphisms of group schemes

Let $S$ be a scheme.

1. (Fibrewise criterion of flatness.) Let $X$ and $Y$ be $S$-schemes locally of finite presentation,
   $f \colon X \to Y$ a morphism over $S$, $x \in X$, $y = f(x)$ and $s \in S$ the image of $x$.
   Then $X$ is flat over $S$ at $x$ and $f_s \colon X_s \to Y_s$ is flat at $x$ if and only if $Y$
   is flat over $S$ at $y$ and $f$ is flat at $x$. In particular, if $X$ and $Y$ are flat over $S$,
   then $f$ is flat if and only if $f_s$ is flat for every $s \in S$.
2. (Étaleness through the fibres.) A morphism $f \colon X \to Y$ locally of finite presentation is
   étale at a point $x$ if and only if it is flat at $x$ and the fibre of $f$ over $f(x)$ is étale
   at $x$ over $\kappa(f(x))$. Consequently, if $X$ and $Y$ are locally of finite presentation over
   $S$ and $f$ is a flat morphism over $S$, then $f$ is étale at a point $x$ of a fibre $X_s$ if and
   only if $f_s$ is.
3. (Group schemes over a field.) Let $k$ be a field and $f \colon G \to H$ a homomorphism of group
   schemes of finite type over $k$. If $f$ is surjective and $H$ is smooth, then $f$ is flat. If $G$
   and $H$ are smooth, then $f$ is étale if and only if its differential $\operatorname{Lie}(G) \to
   \operatorname{Lie}(H)$ at the identity is an isomorphism. For morphisms $\alpha, \beta \colon G
   \to H$ of $k$-schemes preserving the identity, the product $\alpha \beta = m_H \circ (\alpha,
   \beta)$ has differential $d\alpha_e + d\beta_e$ at the identity; in particular multiplication by
   $n$ on a commutative $G$ has differential $n$.

Item 1 is the [fibrewise criterion of flatness](fibrewise-criterion-of-flatness.md); item 2 is
[étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md)
and [étaleness through the fibres](etaleness-through-the-fibres.md); item 3 is
[the flatness of surjective homomorphisms onto reduced groups](surjective-homomorphisms-onto-reduced-groups-are-flat.md)
(a smooth group scheme is reduced), [étale homomorphisms of smooth groups](etale-homomorphisms-of-smooth-groups.md)
and [the differential of a product](differential-of-a-product-of-morphisms.md).

## Depends on

- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphism-of-schemes.md), for the flat
  morphisms of the statement
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for its smooth morphisms
- [Étale morphisms of schemes](../../schemes-and-morphisms/etale-morphism-of-schemes.md), for its
  étale morphisms
- [Group schemes over a base](group-schemes-over-a-base.md), for the group schemes and their
  homomorphisms
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for
  $\operatorname{Lie}(G)$ and the differentials

## Proof depends on

- [Fibrewise criterion of flatness](fibrewise-criterion-of-flatness.md), for item 1
- [Étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md)
  and [étaleness through the fibres](etaleness-through-the-fibres.md), for item 2
- [Surjective homomorphisms onto reduced group schemes are flat](surjective-homomorphisms-onto-reduced-groups-are-flat.md),
  for the flatness in item 3
- [Smooth schemes over a field are reduced](../../schemes-and-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md),
  for the reducedness of a smooth target in item 3
- [Étale homomorphisms of smooth group schemes](etale-homomorphisms-of-smooth-groups.md), for the
  étaleness in item 3
- [Differential of a product of morphisms](differential-of-a-product-of-morphisms.md), for the
  differentials in item 3

## Sources

- A. Grothendieck, avec la collaboration de J. Dieudonné, *Éléments de géométrie algébrique IV.
  Étude locale des schémas et des morphismes de schémas, troisième partie*, Publications
  Mathématiques de l'IHÉS 28 (1966): Théorème (11.3.10) (critère de platitude par fibres), in the
  case 2° (morphisms locally of finite presentation), with $\mathcal{F} = \mathcal{O}_X$.
- The Stacks project: More on Morphisms, Theorem 37.16.2,
  <https://stacks.math.columbia.edu/tag/039C>; Morphisms of Schemes, Lemma 29.37.15,
  <https://stacks.math.columbia.edu/tag/02GU>.
- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>: the
  proof of Proposition 2.3.15, pp. 16–17, and Proposition B.1.4 with its proof.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.00 (2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33 (the
  differential of $n_A$, its additivity and étaleness by homogeneity).

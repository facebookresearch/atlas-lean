# Flatness and étaleness criteria for homomorphisms of group schemes

This node is still to be broken down: the statement is precise, but its proof is not.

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

**Proof sketch.** Item 1 is the [fibrewise criterion of flatness](fibrewise-criterion-of-flatness.md); item 2 is
[étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md),
and its relative clause follows by applying that page to $f$ and to its base change $f_s$, which is
flat and locally of finite presentation and has the same fibre over $f(x)$ as $f$; the flatness in item 3 is
[the flatness of surjective homomorphisms onto reduced groups](surjective-homomorphisms-onto-reduced-groups-are-flat.md)
(a smooth group scheme is reduced). For the étaleness and the differentials in item 3,
[étaleness of multiplication by n on an abelian variety](etale-homomorphisms-of-smooth-groups.md)
and [the differential of a sum of homomorphisms of abelian varieties](differential-of-a-product-of-morphisms.md)
state the cases of multiplication by $n$ and of sums of homomorphisms of abelian varieties; the
general forms are listed under Expansion.

## Depends on

- [Flat morphisms of schemes](../../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/flat-morphism-of-schemes.md), for the flat
  morphisms of the statement
- [Smooth morphisms of schemes](../../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md),
  for its smooth morphisms
- [Étale morphisms of schemes](../../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/etale-morphism-of-schemes.md), for its
  étale morphisms
- [Group schemes over a base](group-schemes-over-a-base.md), for the group schemes and their
  homomorphisms
- [Tangent space at the identity of a group scheme](tangent-space-at-the-identity.md), for
  $\operatorname{Lie}(G)$ and the differentials

## Proof depends on

- [Fibrewise criterion of flatness](fibrewise-criterion-of-flatness.md), for item 1
- [Étaleness at a point through flatness and the fibre](etaleness-at-a-point-through-flatness-and-the-fibre.md),
  for item 2, applied to $f$ and to $f_s$ for its relative clause
- [Étaleness at a prime through the fibres](../../../../RingTheory/algebras-and-differentials/the-tale-locus/is-etale-at-iff-is-etale-at-fiber.md),
  the ring form, at one point, of the relative clause of item 2
- [Surjective homomorphisms onto reduced group schemes are flat](surjective-homomorphisms-onto-reduced-groups-are-flat.md),
  for the flatness in item 3
- [Smooth schemes over a field are reduced](../../../schemes-and-morphisms/flat-smooth-and-etale-morphisms/smooth-morphisms/is-reduced-of-smooth-over-field.md),
  for the reducedness of a smooth target in item 3
- [Étaleness of multiplication by n on an abelian variety](etale-homomorphisms-of-smooth-groups.md),
  for the étaleness of multiplication by $n$ on an abelian variety in item 3
- [Differential of a sum of homomorphisms of abelian varieties](differential-of-a-product-of-morphisms.md),
  for the differentials of sums of homomorphisms of abelian varieties in item 3

Its other inputs are listed under Expansion.

## Expansion

A good expansion has a page for the relative clause of item 2: for a flat morphism $f \colon X \to
Y$ over $S$ of schemes locally of finite presentation over $S$, that $f$ is étale at a point $x$ of
a fibre $X_s$ if and only if $f_s \colon X_s \to Y_s$ is, cited to a source that states this form.
The Stacks project, version of 14 July 2026, commit
[`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac),
Morphisms, Lemma 29.37.17, Tag 0476, states it for every base change: if $f$ is flat and locally of
finite presentation, the open set of points where a base change of $f$ is étale is the inverse image
of the open set of points where $f$ is étale; $f_s$ is the base change of $f$ along $Y_s \to Y$.
It also has pages for the general forms of the last two sentences of item 3: for a
homomorphism $f \colon G \to H$ of smooth group schemes of finite type over a field $k$, that $f$ is
étale if and only if $df_e$ is an isomorphism, from translations after base change to an algebraic
closure and, under flatness, from two criteria at a point: a morphism is étale at a point if and
only if it is flat and G-unramified there (Morphisms, Lemma 29.37.16, Tag 02GV), and a morphism of
schemes locally of finite type over a base is unramified at a point $x$ with
$\kappa(f(x)) = \kappa(x)$ if and only if its map of tangent spaces at $x$ is injective (Varieties,
Lemma 33.16.8, Tag 0B2G); and, for morphisms
$\alpha, \beta \colon G \to H$ of $k$-schemes preserving the identity, that
$d(\alpha \beta)_e = d\alpha_e + d\beta_e$, through the decomposition
$T_{(e, e)}(H \times_k H) = T_e H \oplus T_e H$ (Lemma 33.16.7, Tag 0BEB), on which the
differential of $m_H$ is the addition, with its case of multiplication by $n$ on a commutative $G$.
[Étaleness of multiplication by n on an abelian variety](etale-homomorphisms-of-smooth-groups.md)
and [the differential of a sum of homomorphisms of abelian varieties](differential-of-a-product-of-morphisms.md)
state only the cases of abelian varieties in Milne's proof of Theorem I.7.2.

## Sources

- The Stacks project, version of 14 July 2026 (commit
  [`4ac4815`](https://github.com/stacks/stacks-project/commit/4ac4815d5a00dc2eacab7824cf4e4baafe2773ac)):
  More on Morphisms, Theorem 37.16.2,
  <https://stacks.math.columbia.edu/tag/039C>; Morphisms of Schemes, Lemma 29.37.15,
  <https://stacks.math.columbia.edu/tag/02GU>.
- D. Robert, *Theory of abelian varieties and their moduli spaces*, draft book (version of 7 March
  2023), <https://www.math.u-bordeaux.fr/~damienrobert/pro/publications/books/avtheory.pdf>: the
  proof of Proposition 2.3.15, pp. 16–17, and Proposition B.1.4 with its proof.
- J. S. Milne, *Abelian Varieties*, course notes, version 2.0 (16 March 2008),
  <https://www.jmilne.org/math/CourseNotes/AV.pdf>: the proof of Theorem I.7.2, p. 33 (the
  differential of $n_A$, its additivity and étaleness by homogeneity).

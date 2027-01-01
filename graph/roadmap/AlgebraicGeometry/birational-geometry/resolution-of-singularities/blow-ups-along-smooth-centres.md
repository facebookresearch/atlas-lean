# Blow-ups along smooth centres and total transforms

This node is still to be broken down: the statements are precise, but their proofs are not. It
collects the facts about blow-ups and simple normal crossings that Kollár records with his
definitions, and that the [simple normal crossing divisor](../simple-normal-crossing-divisor.md)
page recalls beside them. In 1, 2, 5 and 6, $X$ is a smooth variety of pure dimension $n$ over a
perfect field $k$, with the notation of that page; these statements are local, so they apply near
every point of a smooth scheme of finite type over $k$. Items 3 and 4 hold for arbitrary schemes.

1. (Coordinates.) If $z_1, \dots, z_n$ is a regular system of parameters of $\mathcal{O}_{x,X}$ at a
   closed point $x$, the closed subschemes $(z_{j_1} = \dots = z_{j_s} = 0)$ are smooth over $k$
   near $x$. A subvariety $Z$ that has simple normal crossings with an snc divisor $E$ is smooth,
   and if no irreducible component of $Z$ is contained in $E$, then $E|_Z$ is an snc divisor on $Z$.
   The condition is needed componentwise: in $\mathbb{A}^2$, for $E = (y = 0)$ and $Z$ the union of
   a point of $E$ and a point off $E$, the equation $y$ of $E$ vanishes on a component of $Z$. An
   ideal sheaf on $X$ is locally monomial, that is, generated near every point by $\prod_i
   z_i^{c_i}$ for suitable local coordinates $z_i$ and natural numbers $c_i$, if and only if it is
   the ideal sheaf of an effective divisor with snc support (Kollár, 16).
2. (Smooth blow-ups.) If $Z \subset X$ is a smooth closed subvariety, the blow-up $B_Z X$ and its
   exceptional divisor $F = \pi_{Z,X}^{-1}(Z)$ are smooth over $k$. The morphism $\pi_{Z,X}$ need
   not be smooth: the blow-up of the origin of $\mathbb{A}^2$ has a projective line as its fibre
   over the origin and points as its other fibres.
3. (Trivial blow-ups.) For a scheme $X$ and an effective Cartier divisor $Z$ on $X$, $\pi_{Z,X}$ is
   an isomorphism and $F = Z$.
4. (Flat base change.) For a flat morphism $h \colon Y \to X$ of schemes and a closed subscheme $Z
   \subset X$, $B_{Z \times_X Y} Y = B_Z X \times_X Y$. Hence, for a smooth $h$, the pull-back $h^*
   \Pi$ of a blow-up sequence $\Pi$ is a blow-up sequence, smooth if $\Pi$ is.
5. (Exceptional sets.) For a birational morphism $g \colon X' \to X$ of varieties, with $X$ smooth,
   $\mathrm{Ex}(g)$ is empty or of pure codimension one in $X'$ (Kollár, Definition 25, citing
   Shafarevich, II.4.4); this is a statement about the support, not that $\mathrm{Ex}(g)$ is an
   effective Cartier divisor. For a smooth blow-up sequence $\Pi$ starting with $X$ in which every
   connected component of every centre has codimension at least $2$,
   $\mathrm{Ex}_{\mathrm{tot}}(\Pi) = \mathrm{Ex}(\Pi)$; a divisorial component of a centre would
   add its inverse image to $\mathrm{Ex}_{\mathrm{tot}}$ without making it exceptional.
6. (Total transforms.) If $E$ is an snc divisor on $X$ and the centres of a smooth blow-up sequence
   $\Pi$ have simple normal crossings with $E$, then the total transform
   $\Pi^{-1}_{\mathrm{tot}}(E)$, the reduced union of the birational transform of $E$ and of the
   exceptional divisors, is an snc divisor.

## Depends on

- [Simple normal crossing divisor](../simple-normal-crossing-divisor.md), for snc divisors,
  blow-ups, blow-up sequences, exceptional sets and total transforms
- [Geometrically reduced variety over a field](../../schemes-and-morphisms/schemes-and-varieties-over-a-field/varieties-over-a-field/is-variety.md),
  for the underlying variety over $k$, which 1, 2, 5 and 6 take smooth and of pure dimension $n$
- [Perfect field](../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Regular local ring and regular system of parameters](../../../RingTheory/local-rings/regular-local-rings/regular-local-ring.md)
- [Effective Cartier ideal sheaves](../../schemes-and-morphisms/ideal-sheaves-closed-subschemes-and-divisors/is-effective-cartier.md)
- [Flat morphisms of schemes](../../schemes-and-morphisms/flat-morphisms-and-descent/flat-morphism-of-schemes.md)
- [Birational morphisms](../../not-yet-classified/birational-resolution/is-birational-morphism.md)

## Proof depends on

- [Blowing up an effective Cartier divisor is an isomorphism](blow-up-of-an-effective-cartier-divisor.md),
  for 3
- [Blowing up commutes with flat base change](blow-up-and-flat-base-change.md), for 4

The proofs of 1, 2, 5 and 6 use the inputs listed under Expansion.

- [Stalks of smooth schemes over a regular ring are regular](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/is-regular-local-ring-stalk-of-smooth.md)
- [Regular local rings are domains](../../../RingTheory/local-rings/regular-local-rings/regular-local-rings-are-domains/is-domain.md)
- [Quotient of a regular local ring by a regular parameter is regular](../../../RingTheory/local-rings/regular-local-rings/quotient-span-singleton-of-not-mem-sq-of.md)
- [Connected and irreducible components of a smooth scheme over a field coincide](../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/connected-component-eq-irreducible-compo-2.md)
- [Degree-one generators of the Rees algebra](../../../RingTheory/ideals-and-constructions/affine-dilatations/rees-degree-one-generators.md)
- [An affine chart of the coordinate ideal](../../../RingTheory/ideals-and-constructions/affine-dilatations/coordinate-chart-presentation.md)
- [The chart parameter generates the extended ideal](../../../RingTheory/ideals-and-constructions/affine-dilatations/parameter-and-extended-ideal.md)
- [Changing the base ring of an affine blowup chart](../../../RingTheory/ideals-and-constructions/affine-dilatations/base-change-of-charts.md)
- [Tensoring with a flat module preserves exactness](../../../RingTheory/modules/flatness-and-faithfully-flat-descent/flat-modules-and-exact-tensor-products/tensor-with-a-flat-module-preserves-exactness.md)
- [Smooth algebras are flat](../../../RingTheory/algebras-and-differentials/smooth-and-formally-smooth-algebras/smooth-algebras-are-flat/flatness-of-the-underlying-module.md)

## Expansion

The remaining inputs are the smoothness criterion at regular points of schemes of finite type over
perfect fields, restriction of coordinate divisors and the local monomial criterion for 1 (Kollár,
16 and Definition 24); the charts $z_j = z_i u_j$ of the blow-up of a coordinate centre, after étale
coordinates, for 2 and 6; and the purity of the exceptional set of a birational morphism to a smooth
variety, for 5 (Shafarevich, II.4.4).
Items 2 and 5 also need the projective bundle description of the exceptional divisor over a smooth
centre of positive codimension.

## Sources

- J. Kollár, "Resolution of singularities – Seattle lecture", arXiv:math/0508332 (version 3),
  <https://arxiv.org/abs/math/0508332v3>, §3: 16 (monomial ideal sheaves, p. 16), Notation 19 and
  Warning 20 (blow-ups, trivial and empty blow-ups, p. 17), Definition 24 (simple normal crossing
  divisors, p. 18), Definition 25 (exceptional sets, total exceptional set and total transform, pp.
  18–19) and 30.1 (pull-back by smooth morphisms, p. 21).
- The Stacks Project, Section 31.33 (Blowing up), <https://stacks.math.columbia.edu/tag/01OF>: Lemma
  31.33.3 (Tag 0805, flat base change) and Lemma 31.33.7 (Tag 0807, blowing up an effective Cartier
  divisor).
- I. R. Shafarevich, *Basic Algebraic Geometry 1*, second edition, Springer, 1994: II.4.4 (the
  exceptional set of a birational morphism to a smooth variety), as cited in Kollár's Definition 25.

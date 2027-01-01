# Finite étale coverings are étale-locally split

Let $f:Y\to X$ be a finite étale morphism of schemes. For each $x\in X$ there are an
étale map $g:U\to X$, a point $u\in U$ with $g(u)=x$, and a decomposition into open
and closed subschemes

$$
Y\times_X U=\coprod_{j=1}^n V_j
$$

such that each projection $V_j\to U$ is an isomorphism. The residue field extension
at $u$ is not required to be trivial. The number of copies $n$ is the degree of $f$
at $x$, including $n=0$ for an empty fibre. In particular, there is a jointly
surjective family of étale maps to $X$ on each of which the pullback is a finite
disjoint union of copies of the base. The family may be empty if $X$ is empty.

## Depends on

- [Finite étale morphisms](../../etale-fibre-frobenius/finite-etale.md)
- [Étale morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphism-of-schemes.md), for the neighbourhood map
- [Local freeness and degree](finite-locally-free-degree.md), for the locally constant degree of the finite étale map, which is flat and locally of finite presentation

## Proof depends on

- [Étale morphisms are the flat, formally unramified morphisms locally of finite presentation](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/etale-morphisms/etale-iff-flat-and-formally-unramified.md),
  for $f$ being unramified
- [Étale-local decomposition of finite unramified morphisms](finite-unramified-morphisms-as-closed-immersions.md), for closed immersions all meeting the marked fibre
- [Openness of closed immersions flat over the base of an étale map](../../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/closed-and-open-immersions/of-is-closed-immersion-of-flat-comp-of-e.md), with the identity of the base as that map: each étale closed immersion is an open immersion
- [Finite coproducts of finite étale coverings](finite-coproducts-of-finite-etale-coverings.md), for disjoint unions of copies of the base, including the empty union

## Expansion

As $f$ is étale it is unramified, so the decomposition of finite unramified morphisms gives an
étale neighbourhood over which $Y \times_X U$ is a finite disjoint union of closed immersions
$V_j \to U$ whose images all contain $u$ (no $V_j$ at all if the fibre is empty). Each $V_j \to U$
is also étale, hence an open immersion, and after shrinking $U$ to the intersection of their images
each $V_j \to U$ is an isomorphism.

The remaining neighbourhood comparison concerns a finite family of open immersions
whose images all contain $u$: a single restriction to their common image must work
for every sheet, with the empty intersection interpreted as $U$. The degree comparison
must count the copies on this restriction, not the points of the original residue fibre.

## Sources

- The splitting and the count are derived here. For the conventions and properties of
  étale maps see the mathlib Community, *mathlib4*, revision
  `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `AlgebraicGeometry.Etale`,
  `AlgebraicGeometry.Etale.etale_isStableUnderBaseChange` and
  `AlgebraicGeometry.Etale.iff_flat_and_formallyUnramified` in
  `Mathlib/AlgebraicGeometry/Morphisms/Etale.lean`, lines 37–40, 67–69 and 134–137.
- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Lemma 41.18.3 (Tag 04HN) and its proof (not read; unverified);
  Lemma 41.17.3 (Tag 04HJ) (not read; unverified);
  Lemma 41.18.1 (Tag 04HL) (not read; unverified);
  Lemma 29.49.2 (Tag 02KB) (not read; unverified).

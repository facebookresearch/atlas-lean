# Finite locally constant sheaves are represented by finite étale coverings

Let $X$ be a scheme. A sheaf of sets $\mathcal{F}$ on the small étale site $X_{\mathrm{et}}$ is
*finite locally constant* if there is an étale covering $\{U_i \to X\}$ such that each restriction
$\mathcal{F}|_{U_i}$ is the constant sheaf with value a finite set. Then the following are
equivalent:

1. $\mathcal{F}$ is finite locally constant;
2. $\mathcal{F}$ is isomorphic to the sheaf $U \mapsto \operatorname{Hom}_X(U, V)$ represented by
   some finite étale morphism $V \to X$.

A finite étale morphism is étale-locally a finite disjoint union of isomorphisms, which gives
2 ⇒ 1. Conversely, over the members $U_i$ of a covering $\mathcal{F}|_{U_i}$ is represented by a
finite étale $V_i \to U_i$, a finite disjoint union of copies of $U_i$; the isomorphisms of the
restrictions to $U_i \times_X U_j$ form a descent datum for these schemes, as in
[Descent data and sheaves whose restrictions are representable](descent-data-and-sheaves-with-representable-restrictions.md).
That descent datum is effective as the $V_i \to U_i$ are affine
([Effective fpqc descent for affine morphisms](../../../algebraic-stacks/flat-descent/effective-fpqc-descent-for-affine-morphisms.md)),
and the descended $V \to X$ is finite and étale, since both properties are fpqc local on the base
([Finiteness is fpqc local on the base](../../../schemes-and-morphisms/descent-of-properties-of-morphisms/finite-is-fpqc-local-on-the-base.md),
[Being étale is fpqc local on the base](../../../schemes-and-morphisms/descent-of-properties-of-morphisms/etale-is-fpqc-local-on-the-base.md)).

## Depends on

- [Finite étale coverings are étale-locally split](../galois-category-of-finite-etale-coverings/finite-etale-coverings-are-etale-locally-split.md),
  for 2 ⇒ 1
- [The small étale site is subcanonical](small-etale-site-is-subcanonical.md), for the sheaf
  represented by $V$
- [The constant sheaf on the small étale site](constant-sheaf-on-the-small-etale-site.md), for
  constant sheaves with finite value

## Proof depends on

- [Descent data and sheaves whose restrictions are representable](descent-data-and-sheaves-with-representable-restrictions.md),
  for the descent datum of the $V_i$
- [Effective fpqc descent for affine morphisms](../../../algebraic-stacks/flat-descent/effective-fpqc-descent-for-affine-morphisms.md),
  for its effectivity
- [Finiteness is fpqc local on the base](../../../schemes-and-morphisms/descent-of-properties-of-morphisms/finite-is-fpqc-local-on-the-base.md),
  for $V \to X$ finite
- [Being étale is fpqc local on the base](../../../schemes-and-morphisms/descent-of-properties-of-morphisms/etale-is-fpqc-local-on-the-base.md),
  for $V \to X$ étale

## Sources

- The Stacks Project, <https://stacks.math.columbia.edu>, at commit
  `a04446e57ec1fbc252a871afcec7752fb2807b14` of <https://github.com/stacks/stacks-project>:
  Definition 59.64.1 (Tag 03RU), finite locally constant sheaves; Lemma 59.64.4 (Tag 03RV) and its
  proof; Lemma 35.39.1 (Tag 02W5); Lemma 35.37.1 (Tag 0245); Lemmas 35.23.25 (Tag 02LA) and
  35.23.31 (Tag 02VN).

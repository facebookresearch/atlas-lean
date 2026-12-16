# Unbounded resolution methods and total derivation

For complexes of modules over a ring, K-projective, K-injective and K-flat models compute
total derived functors through quasi-isomorphism localization. A K-injective complex has
all maps from acyclic complexes homotopic to zero; a K-projective complex has the dual
property. K-flatness concerns preservation of acyclicity under balanced tensoring.

Bounded-below complexes of injectives and bounded-above complexes of projectives supply
basic cases. Morphisms with K-injective targets or K-projective sources are represented
by homotopy classes, and quasi-isomorphisms between such models are homotopy equivalences.
Unbounded existence and extension to other abelian categories are separate theorems.
Objectwise projective or injective resolutions do not establish the K-property for an
unbounded complex: an acyclic complex of free modules can fail to be contractible. The
module case has unbounded K-projective and K-injective replacements; other abelian
categories retain the hypotheses of their own existence theorems.

## Model criteria and existing counterparts

K-injective and K-projective predicates express nullhomotopy of maps from or to acyclic
complexes. Their bounded injective/projective cases and the derived-category comparison of
homotopy classes are mathematical landmarks for the unbounded theory. A quasi-isomorphism
between two K-injective models, or between two K-projective models, is a homotopy equivalence.

The wider scope includes existence of unbounded models for module complexes, K-flatness,
total derived functors, natural transformations and composition under acyclicity or
model-preservation hypotheses. The module case and other abelian categories remain separate.

## Expansion

- Define a complex $P$ in an abelian category $\mathcal A$ to be K-projective when the complex of abelian groups $\operatorname{Hom}^\bullet(P,X)$, with $\operatorname{Hom}^n(P,X)=\prod_p\operatorname{Hom}(P^p,X^{p+n})$, is acyclic for every acyclic complex $X$ (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a complex $I$ in an abelian category $\mathcal A$ to be K-injective when the complex of abelian groups $\operatorname{Hom}^\bullet(X,I)$, with $\operatorname{Hom}^n(X,I)=\prod_p\operatorname{Hom}(X^p,I^{p+n})$, is acyclic for every acyclic complex $X$ (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a K-projective resolution of a complex $X$ as a quasi-isomorphism $P\to X$ with $P$ K-projective (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a K-injective resolution of a complex $X$ as a quasi-isomorphism $X\to I$ with $I$ K-injective (Spaltenstein, 1988, Introduction, Definition before Theorem C).
- Define a complex $X$ in an abelian category to be acyclic when $H^n(X)=0$ for every $n$ (used without definition in Spaltenstein, 1988, Introduction).
- Define a morphism of complexes $f:X\to Y$ in an abelian category to be a quasi-isomorphism when the induced maps $H^n(X)\to H^n(Y)$ are isomorphisms for every $n$ (Spaltenstein, 1988, Introduction).
- Define the homotopy category $K(\mathcal A)$ of an abelian category $\mathcal A$ as the category whose objects are the complexes in $\mathcal A$ and whose morphisms are the homotopy classes of morphisms of complexes (Spaltenstein, 1988, Introduction).

## Depends on

- [The derived category](derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Homotopy equivalence](chain-homotopy-equivalence.md)
- [The full Hom cochain complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)
- [Characterizations of K-projective complexes](k-projective-characterizations.md)
- [Characterizations of K-injective complexes](k-injective-characterizations.md)
- [K-projective resolutions in abelian categories with exact direct limits and enough projectives](k-projective-resolutions-with-exact-direct-limits.md)
- [K-injective resolutions of module complexes](k-injective-resolutions-of-module-complexes.md)
- [K-injective resolutions of sheaf complexes](k-injective-resolutions-of-sheaf-complexes.md)

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- The Stacks Project, *Derived Categories*, “K-injective complexes” ([Tag 070G](https://stacks.math.columbia.edu/tag/070G)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.

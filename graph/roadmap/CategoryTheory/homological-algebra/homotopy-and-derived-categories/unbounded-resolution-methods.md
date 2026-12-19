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

Separate model existence, invariance under quasi-isomorphisms, and localization-based
uniqueness. Include natural transformations and comparison with degreewise derived
functors. For composition comparisons, state the acyclicity or model-preservation
conditions needed to compute a composite by successive derivation. Begin with module
categories, then distinguish which arguments extend to other abelian categories.

### Original-resolution and Cartan–Eilenberg comparisons

Keep a specified injective, projective or Cartan–Eilenberg resolution in the computation
statement. Compare through its original augmentation and chain maps; identify the row
homology resolutions and the same signed totalization when a bicomplex is used.
A quasi-isomorphism to a chosen replacement does not make the original terms injective,
and an objectwise resolution does not establish an unbounded K-property.

Develop coefficient naturality of the original model readers before comparing their
cohomology. For unrestricted integer-indexed Cartan–Eilenberg totals, separate the
original-category augmentation comparison, the mapped page identification and the
compatible cycle-image lifting needed for convergence. Each has its own hypotheses
and original maps.

## Depends on

- [The derived category](derived-category.md)
- [Cochain complexes](../complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Homotopy equivalence](chain-homotopy-equivalence.md)
- [The full Hom cochain complex](../complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Publication supplement

15 December 2026. The public [supplied resolution model and Ext-action source](https://github.com/facebookresearch/atlas-lean/pull/54727)
retains actual projective resolutions, augmentations and resolution-map homotopies.
Native validation is pending. Unbounded K-model existence and the original
Cartan–Eilenberg convergence argument retain their separate hypotheses and proof obligations.

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- The Stacks Project, *Derived Categories*, “K-injective complexes” ([Tag 070G](https://stacks.math.columbia.edu/tag/070G)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.


## Further public source, 15 December 2026

[All-integer Cartan–Eilenberg horseshoe data](https://github.com/facebookresearch/atlas-lean/pull/54802)
provides resolution rows and augmentation maps. [Specified injective-model
comparisons](https://github.com/facebookresearch/atlas-lean/pull/54795) and [single-complex
cycles and adjunctions](https://github.com/facebookresearch/atlas-lean/pull/54807) supply
additional model readers. Native validation is pending; these source batches do not
discharge the unrestricted convergence or ordinary Postnikov abutment requirements.

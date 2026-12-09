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

Separate the categorical model criteria from construction of the replacement functors.

1. Prove the bounded injective and projective model criteria with the actual support bounds.
   For an unbounded replacement, construct the complex, its augmentation or inclusion,
   quasi-isomorphism and K-property from the hypotheses of the category's existence theorem.
   Keep the module case distinct from a Grothendieck or other abelian setting; an assumed
   replacement factory or assumed quasi-isomorphism is not a construction.
2. Identify localized morphisms using the homotopy classes of maps into K-injective targets
   or out of K-projective sources. Derive the comparison and its independence of the model
   and of the representative. Termwise injectivity or projectivity is insufficient in the
   unbounded case.
3. Construct total derivation, natural-transformation transport and the composition
   comparison from the actual model maps. State the acyclicity or model-preservation
   conditions that allow a composite to be computed by successive derivation.
   Compare the resulting total derived functors with degreewise derived functors.
4. Compare bounded and unbounded computations only after binding their augmentations,
   coefficient functors, support conditions and localization maps. Keep exactness and
   preservation of a particular product or limit as distinct hypotheses.

## Completion criteria

The replacement includes its actual object and morphism operations, augmentation naturality,
quasi-isomorphism and K-property. The comparison satisfies identity, composition and
coefficient naturality on its stated models. Integer-indexed cases include a genuine
unbounded complex and a nonidentity map, and the argument accounts for the actual universe
and size hypotheses. A degreewise resolution label, a model isomorphism given as an input,
or a bounded special case does not establish an unbounded computation theorem.

## Depends on

- [The derived category](derived-category.md)
- [Cochain complexes](../../../HomologicalAlgebra/complexes-and-homology/cochain-complex.md)

## Proof depends on

- [Homotopy equivalence](chain-homotopy-equivalence.md)
- [The full Hom cochain complex](../../../HomologicalAlgebra/complexes-and-homology/hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Sources

- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.
- Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994, [book](https://doi.org/10.1017/CBO9781139644136), “The Derived Category”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- The Stacks Project, *Derived Categories*, “K-injective complexes” ([Tag 070G](https://stacks.math.columbia.edu/tag/070G)), at revision `a04446e57ec1fbc252a871afcec7752fb2807b14`.

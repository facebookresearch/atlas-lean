# Homogeneous submodules and subsemirings

A homogeneous substructure contains the degree components of each of its elements. For submodules this test can be made using an additive decomposition before a grading is chosen on the scalar semiring. For subsemirings one can ask which generating sets preserve the property, or start inside any subsemiring and form its homogeneous core.

## Submodules and their components

- [A submodule closed under all degree projections](projection-closed-submodule.md)
- [Testing membership in a submodule one degree at a time](submodule-membership.md)
- [Homogeneous submodules in a compatibly graded semimodule](graded-submodule-data.md)
- [Homogeneous submodules agreeing in every degree are equal](equality-on-module-pieces.md)

## Subsemirings and their generators

- [A subsemiring closed under all degree projections](homogeneous-subsemiring.md)
- [Testing membership in a subsemiring one degree at a time](subsemiring-membership.md)
- [A component-closed set generates a homogeneous subsemiring](projection-closed-generators.md)
- [Homogeneous elements generate a homogeneous subsemiring](homogeneous-generators.md)

## Core of a subsemiring

- [The homogeneous core of a subsemiring](subsemiring-core.md)
- [The homogeneous core stays inside the original subsemiring](core-contained.md)
- [Inclusion of subsemirings preserves inclusion of their homogeneous cores](core-monotone.md)

## Related ideal constructions

- [Testing membership in a homogeneous ideal by degree](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/componentwise-membership.md)
- [Homogeneous generators characterize homogeneous ideals](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/characterization-by-homogeneous-generators.md)
- [The homogeneous core of an ideal](https://github.com/facebookresearch/atlas-lean/blob/756084124bba2c6a555d837046908f321601849d/graph/roadmap/RingTheory/commutative-rings/homogeneous-ideals-and-their-radicals/homogeneous-core.md)

## Sources

- R. Hazrat, [*Graded Rings and Graded Grothendieck Groups*](https://arxiv.org/pdf/1405.5071v4), arXiv:1405.5071v4 (2 February 2016), §1.1.5, p. 25, and §§1.2.1–1.2.2, pp. 33–34, for graded subrings and submodules in its abelian grading-group setting. The generated subsemirings and their cores are treated by the pinned declarations on the respective pages.

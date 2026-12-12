# Filtered rings and additive groups

An increasing filtration records which elements are available by each index. The earlier part at an index is specified by its least-upper-bound property; it need not have a predecessor index. For a semiring or a module there is also a compatibility rule: multiplying two elements or applying a scalar determines the level in which the result must lie. These rules do not assert a direct-sum decomposition.

## Levels and predecessors

- [A filtration and the least upper bound of earlier levels](earlier-levels.md)
- [The earlier part is bounded by the current level](comparison-with-current-level.md)
- [The preceding integer level supplies the earlier part](integer-predecessor.md)

## Products and scalar actions

- [A semiring filtration compatible with the unit and multiplication](semiring-filtration.md)
- [Constructing an integer-indexed semiring filtration](integer-semiring-filtration.md)
- [A filtered module over a filtered semiring](module-filtration.md)
- [Constructing an integer-indexed module filtration](integer-module-filtration.md)

## Related ideal constructions

The following articles concern decreasing ideal filtrations or algebras built from powers of an ideal, not the increasing filtration predicate above.

- [Ideal filtrations and the adic filtration](https://github.com/facebookresearch/atlas-lean/blob/6b2b218929f1ef34bc79c6f366b5f9a0bbc443aa/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/ideal-filtration.md)
- [Stable ideal filtrations](https://github.com/facebookresearch/atlas-lean/blob/6b2b218929f1ef34bc79c6f366b5f9a0bbc443aa/graph/roadmap/RingTheory/local-rings/adic-completion/artin-rees-and-krull-intersection/stable-filtration.md)
- [Degree-one generators of the Rees algebra](https://github.com/facebookresearch/atlas-lean/blob/9e885141780c33ec7d8293980028f6a70223e872/graph/roadmap/RingTheory/ideals-and-constructions/affine-dilatations/rees-degree-one-generators.md)

## Sources

- C. Schnell, [*Algebraic D-modules*](https://www.math.stonybrook.edu/~cschnell/pdf/notes/d-modules.pdf), Stony Brook 2019 course notes (PDF dated 25 August 2019), Lecture 2, Definitions 2.6 and 2.11, pp. 7–8, for the product rule on an exhaustive filtration by linear subspaces and the compatible-module rule in the Weyl-algebra setting, respectively.

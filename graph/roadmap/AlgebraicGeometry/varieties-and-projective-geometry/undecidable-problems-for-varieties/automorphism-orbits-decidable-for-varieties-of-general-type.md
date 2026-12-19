# Automorphism orbits meeting a subvariety are decidable for varieties of general type

For a nice variety of general type, whether some automorphism maps a given point into a given subvariety is decidable.

If $X$ is a smooth projective geometrically integral variety of general type in Poonen’s finite-input setting, then the problems of deciding, given a closed point $x \in X$ and a nice subvariety $Z \subseteq X$, whether some automorphism of $X$ maps $x$ into $Z$, and its uniform version, are decidable, because $\operatorname{Aut} X$ is finite and computable as a subgroup of some $\mathrm{PGL}_n$ acting on some pluricanonical image of $X$.

## Depends on

- [Geometrically reduced variety over a field](../../schemes-and-morphisms/varieties-over-a-field/is-variety.md)
- [Smooth morphisms of schemes](../../schemes-and-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Projectivity over a field](../../not-yet-classified/projective-space/is-projective.md)
- [General type growth](../../not-yet-classified/plurigenus-families/has-general-type-growth.md), for the canonical line bundle
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

See Expansion.

## Expansion

Poonen states in Remark 1.3 without proof that the automorphism group is finite and computable via a pluricanonical image. Link that finiteness and an effective recovery of the automorphisms of the original variety from its pluricanonical model, including the descent check if the input asks for automorphisms over $\mathbb Q$. Once this finite list is available, evaluate each image of the point and test membership in the target.

## Sources

- B. Poonen, "Automorphisms mapping a point into a subvariety", *Journal of Algebraic Geometry* 20(4):785–794, 2011, doi:[10.1090/S1056-3911-2011-00543-2](https://doi.org/10.1090/S1056-3911-2011-00543-2); read as arXiv:0902.3571v1 ([arXiv](https://arxiv.org/abs/0902.3571v1)), whose numbering is used: Remark 1.3.

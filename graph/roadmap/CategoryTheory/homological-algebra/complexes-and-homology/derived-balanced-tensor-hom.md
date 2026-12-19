# Derived balanced tensor and tensor–Hom

For a ring R, a complex of right R-modules and a complex of left R-modules have a balanced
tensor complex of abelian groups. Its total differential includes the sign determined by
the degree of the first input. K-flat replacements give the derived balanced tensor object;
ordinary tensor complexes compute it under their acyclicity or flatness hypotheses.

For bimodules over composable rings, derived associativity and tensor–Hom adjunction compare
the resulting module actions on the appropriate sides. Hom targets can be computed through
K-injective models. Commutative monoidal tensoring is a specialization of this balanced
construction, not its definition over an arbitrary ring.

## Expansion

Distinguish the raw adjunction, model independence, and derived associativity and adjunction.
Show when replacing one tensor input suffices. Treat commutative monoidal tensoring and
classical Künneth statements as consequences with their required flatness and convergence
conditions.

### Original tensor and coefficient diagrams

Compare tensor and Hom constructions through specified model maps with independent
cochain and derived degrees. Retain the balanced module actions and the original signed
total differential. Identity, composition and source/target coefficient naturality are
laws of those canonical maps, including noninvertible coefficient transformations.

Separate exact finite-total transport from the interchange of a tensor or coefficient
functor with an infinite product total. The latter retains its own product, support or
model-computation assumptions. Nonflat module examples test which ordinary maps survive
and which stronger comparison hypotheses must be earned.

## Depends on

- [The derived category](../homotopy-and-derived-categories/derived-category.md)
- [The balanced tensor complex](balanced-tensor-complex.md)
- [K-flat and K-injective model methods](../homotopy-and-derived-categories/unbounded-resolution-methods.md)

## Proof depends on

- [The full Hom cochain complex](hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Publication supplement

15 December 2026. Public source for [supplied resolution maps](https://github.com/facebookresearch/atlas-lean/pull/54727)
and [exact target comparison maps](https://github.com/facebookresearch/atlas-lean/pull/54731)
provides original-model and coefficient comparison support. Native validation is pending;
K-flat balanced tensor computation and infinite-product interchange retain their own
model, support and preservation obligations.

Further source supplement, 15 December 2026: [right tensor coefficient and universe transport](https://github.com/facebookresearch/atlas-lean/pull/54745)
retains original balanced tensor, ordinary derived and Ext coefficient maps, their additive
laws and lifted scalar actions. Native validation is pending. The K-flat computation and
infinite-product comparison milestones retain their stated assumptions.

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Homology” and “Derived Functors of Tensor Product and Hom”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.


## Further public source, 15 December 2026

[Right tensor universe transport and matrix clients](https://github.com/facebookresearch/atlas-lean/pull/54822)
extends the [right tensor coefficient source](https://github.com/facebookresearch/atlas-lean/pull/54745).
[Single-complex adjunction APIs](https://github.com/facebookresearch/atlas-lean/pull/54807)
provide additional Hom comparison interfaces. Native validation is pending; K-flat
computation and infinite-product interchange retain their own preservation hypotheses.


Additional public source, 15 December 2026: [negative-cyclic countable-product models](https://github.com/facebookresearch/atlas-lean/pull/54844)
include nonzero mixed-class clients. Native validation is pending; the relevant
product and comparison hypotheses remain part of the existing development criteria.

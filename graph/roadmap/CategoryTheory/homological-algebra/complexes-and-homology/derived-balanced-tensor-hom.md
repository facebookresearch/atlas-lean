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

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Homology” and “Derived Functors of Tensor Product and Hom”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.

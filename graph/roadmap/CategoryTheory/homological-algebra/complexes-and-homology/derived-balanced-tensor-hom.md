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

### All-degree Tor computations and maps

For a commutative ring, develop a reusable computation interface from an actual
functorial K-flat replacement of integer complexes, together with its natural
quasi-isomorphism to the identity. Construction of such replacement data is a
separate prerequisite. Compare tensor homology in cohomological degree $-n$
with the native derived tensor bifunctor in degree $n$, for every $n\geq 0$,
using an actual projective resolution and its augmentation.

Build the comparison first on objects and then on maps in both module
variables. Compatible maps of resolutions must induce the same homology map;
different resolutions must yield the same comparison. Compare two replacement
models through the canonical derived-category comparison, with identity,
composition and inverse coherence. These constructions should retain arbitrary
coefficient modules. Flatness and support bounds enter their own computation
and vanishing results.

Use a scalar periodic resolution as a computation client only after proving
its augmentation and exactness conditions. Include a nonflat coefficient
example with a nonzero higher Tor group and actual induced maps. This client
tests the all-degree and naturality interfaces; its periodicity hypotheses
remain local to that computation.

## Depends on

- [The derived category](../homotopy-and-derived-categories/derived-category.md)
- [The balanced tensor complex](balanced-tensor-complex.md)
- [K-flat and K-injective model methods](../homotopy-and-derived-categories/unbounded-resolution-methods.md)

## Proof depends on

- [The full Hom cochain complex](hom-cochains-from-a-chain-complex/hom-cochain-complex.md)

## Sources

- Henri Cartan and Samuel Eilenberg, *Homological Algebra*, Princeton University Press, 1956, [book](https://doi.org/10.1515/9781400883844), “Homology” and “Derived Functors of Tensor Product and Hom”.
- Sergei I. Gelfand and Yuri I. Manin, *Methods of Homological Algebra*, second edition, Springer, 2003, [Derived Categories and Derived Functors](https://doi.org/10.1007/978-3-662-12492-5_3), [Introduction to Homotopic Algebra](https://doi.org/10.1007/978-3-662-12492-5_5).
- Nicolas Spaltenstein, [*Resolutions of unbounded complexes*](https://www.numdam.org/item/CM_1988__65_2_121_0/), Compositio Mathematica, 1988.

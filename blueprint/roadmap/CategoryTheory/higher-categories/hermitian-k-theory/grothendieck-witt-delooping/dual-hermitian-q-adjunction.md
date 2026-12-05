# The dual hermitian Q-construction

For each $n$, the functor $Q_n\colon\mathrm{Cat}^{\mathrm p}_\infty\to\mathrm{Cat}^{\mathrm p}_\infty$ has a left adjoint $\mathrm dQ_n$ given by tensoring by $I_n$. These left adjoints assemble into a cosimplicial Poincaré category. The initial-vertex kernels $\operatorname{Null}_n$ of $Q_{n+1}\to Q_0$ have left adjoints $\mathrm d\operatorname{Null}_n$ given by the quotient of $\mathrm dQ_{n+1}$ by the initial vertex.

## Proof sketch

Use the tensor–cotensor equivalence and perfect face-diagram structures. Passing to Poincaré objects of the internal functor-category comparison identifies the full Poincaré adjunction. The simplicial maps transpose coherently to the cosimplicial maps, and fibre/quotient adjunctions produce dNull.

## Depends on

- [The interval-diagram description of hermitian Q](../hermitian-diagrams-and-cobordism/hermitian-q-interval-diagram-description.md)
- [The hermitian tensor–cotensor adjunction](../hermitian-diagrams-and-cobordism/hermitian-tensor-cotensor-adjunction.md)
- [Perfect duality on finite-complex face diagrams](../hermitian-diagrams-and-cobordism/finite-complex-hermitian-diagram-duality.md)
- [The Poincaré category of exact functors](poincare-exact-functor-category.md)
- [Restriction and Kan extension characterize Poincaré–Verdier sequences](../poincare-verdier-sequences/poincare-verdier-structure-criterion.md)

## Expansion

1. Use the tensor by the interval-poset object as the left adjoint degree by degree. Take the quotient of the initial vertex for the null adjoint and compare all simplex operators via the tensor–cotensor adjunction.

## Sources

- Calmès et al., Hermitian K-theory for stable infinity-categories II: Cobordism categories and additivity, Acta Mathematica 235 (2025), 149–400, DOI 10.4310/acta.2025.n235.n2.a1 — [publication](https://doi.org/10.4310/acta.2025.n235.n2.a1). Checked edition: Author version arXiv:2009.07224v5, 14 April 2025; numbered locators and printed pages refer to that edition. Lemma 3.3.9, Definition 3.3.10 and Remark 3.3.11, pp. 81–82.

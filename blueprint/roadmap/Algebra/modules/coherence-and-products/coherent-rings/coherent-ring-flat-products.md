# Products of flat modules over a coherent ring are flat

For a coherent commutative ring $R$ and any family of flat $R$-modules $(M_i)_{i\in I}$, the product $\prod_iM_i$ is flat. The index set and modules are unrestricted.

## Proof sketch

Test a finitely generated ideal $J$. It is finitely presented by coherence, so its product comparison is bijective. The unrestricted naturality square for $J\hookrightarrow R$ commutes. Its bottom coordinate tensor maps are injective by flatness of each $M_i$; their product is injective coordinatewise. The comparison for the regular first factor $R$ is bijective. Hence $J\otimes_R\prod_iM_i\to R\otimes_R\prod_iM_i$ is injective. The finitely generated ideal criterion proves flatness.

## Depends on

- [Coherent ring](../../../../GroupTheory/presentations-and-decision-problems/coherence-of-one-relator-groups/coherent-2.md)
- [Finitely generated ideals test flatness](flatness-finitely-generated-ideal-test.md)

## Proof depends on

- [Finite presentations commute with products under tensor](../../finite-presentations-and-tensor-products/finite-presentation-tensor-products.md)
- [The tensor comparison with an arbitrary product](../tensor-tests/arbitrary-product-tensor-comparison.md)
- [Pi Right Hom factor naturality](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-factor-naturality.md)
- [Pi Right Hom finite Factor bijective](../../../../LinearAlgebra/multilinear-algebra/tensor-algebra-maps-and-finite-projective-produc/pi-right-hom-finite-factor-bijective.md)
- [Ideal criterion for flatness of a module over a commutative ring](../../../../RingTheory/modules/flatness-ideal-criterion.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21655), 10.90.6(1)⇒(2), 05CZ.

# Flat scalar powers force coherence

If $R^A$ is flat over a commutative ring $R$ for every set $A$, then $R$ is coherent.

## Proof sketch

For a finitely generated ideal $J$, flatness gives injectivity of $J\otimes_RR^A\to R\otimes_RR^A$. On a pure tensor $r\otimes a$, the regular scalar comparison $\chi_R^A$ sends it to $(a(i)r)_i=(ra(i))_i$, the value of the left tensor unit equivalence. The two maps therefore agree by tensor induction. Naturality for $J\hookrightarrow R$ identifies the composite of the tensor inclusion with $\chi_R^A$ with the composite of $\chi_J^A$ and the coordinatewise inclusion $J^A\hookrightarrow R^A$. Thus $\chi_J^A$ is injective. Finite generation makes it surjective. The FP power criterion now makes $J$ finitely presented, which is coherence.

## Depends on

- [Coherent ring](../../../../GroupTheory/presentations-and-decision-problems/coherence-of-one-relator-groups/coherent-2.md)
- [Finitely generated ideals test flatness](flatness-finitely-generated-ideal-test.md)
- [The scalar-power tensor comparison](../tensor-tests/scalar-power-tensor-comparison.md)

## Proof depends on

- [Ideal criterion for flatness of a module over a commutative ring](../../../../RingTheory/modules/flatness-ideal-criterion.md)
- [Scalar-power comparison is natural in the module](../tensor-tests/scalar-power-comparison-naturality.md)
- [The scalar comparison is the product comparison followed by unit maps](../tensor-tests/product-and-scalar-power-comparison.md)
- [Scalar-power surjectivity characterizes finite generation](../tensor-tests/scalar-power-surjectivity-finite-generation.md)
- [Scalar-power bijections characterize finite presentation](../tensor-tests/scalar-power-bijection-finite-presentation.md)
- [The left tensor unit equivalence](../tensor-tests/left-tensor-unit.md)
- [Induction on pure tensors and addition](../tensor-tests/tensor-product-pure-additive-induction.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21655), 10.90.6(3)⇒(1), 05CZ.

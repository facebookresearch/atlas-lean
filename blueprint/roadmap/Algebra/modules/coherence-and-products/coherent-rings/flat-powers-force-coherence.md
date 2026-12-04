# Flat scalar powers force coherence

If $R^A$ is flat over a commutative ring $R$ for every set $A$, then $R$ is coherent.

## Proof sketch

For a finitely generated ideal $J$, flatness gives injectivity of $J\otimes_RR^A\to R\otimes_RR^A$. The regular scalar comparison is the unit isomorphism, and scalar comparison naturality makes its composite equal to the coordinate inclusion composed with $\chi_J^A$. Thus $\chi_J^A$ is injective. Finite generation makes it surjective. The FP power criterion now makes $J$ finitely presented, which is coherence.

## Depends on

- [coherentR](coherent-ring.md)
- [The scalar-power tensor comparison](../tensor-tests/scalar-power-tensor-comparison.md)

## Proof depends on

- [flatAllIdeals](../../../../RingTheory/modules/flatness-ideal-criterion.md)
- [Scalar-power comparison is natural in the module](../tensor-tests/scalar-power-comparison-naturality.md)
- [The scalar comparison is the product comparison followed by unit maps](../tensor-tests/product-and-scalar-power-comparison.md)
- [Scalar-power surjectivity characterizes finite generation](../tensor-tests/scalar-power-surjectivity-finite-generation.md)
- [Scalar-power bijections characterize finite presentation](../tensor-tests/scalar-power-bijection-finite-presentation.md)
- [The regular scalar-power comparison is the unit equivalence](regular-scalar-power-unit-comparison.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21655), 10.90.6(3)⇒(1),05CZ. The complete source passage and the explicit deduction above supply the proof.

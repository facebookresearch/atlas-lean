# Scalar-power surjectivity characterizes finite generation

An $R$-module $M$ over a commutative ring is finitely generated if and only if $\chi_M^A:M\otimes_RR^A\to M^A$ is surjective for every set $A$.

## Proof sketch

Use product-comparison surjectivity and the scalar/unit comparison in the forward direction. In the reverse direction take $A$ to be the underlying set of $M$ and lift its diagonal element. The test quantifier must include this index set; it is not restricted to finite or countable sets.

## Depends on

- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [fg](../../../../RingTheory/modules/finitely-generated-module.md)

## Proof depends on

- [Finite generation makes all product comparisons surjective](finite-generation-product-tensor-surjectivity.md)
- [The scalar comparison is the product comparison followed by unit maps](product-and-scalar-power-comparison.md)
- [A diagonal scalar-power preimage detects finite generation](diagonal-power-test-finite-generation.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21163), 059J. The complete source passage and the explicit deduction above supply the proof.

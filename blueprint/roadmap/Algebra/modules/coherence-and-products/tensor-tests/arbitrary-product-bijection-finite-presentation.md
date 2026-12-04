# Arbitrary-product bijections characterize finite presentation

For a commutative ring $R$, $M$ is finitely presented if and only if $\Pi_M$ is bijective for every family $(N_i)$ of $R$-modules indexed by any set.

## Proof sketch

The forward direction is the existing FP product theorem. In the reverse direction specialize to the constant family $R$ and use the scalar/unit bridge and scalar-power criterion. No flatness of the $N_i$ is required.

## Depends on

- [The tensor comparison with an arbitrary product](arbitrary-product-tensor-comparison.md)
- [Kernel presentation agrees with finite free presentation over a ring](kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [FPprod](../../finite-presentations-and-tensor-products/finite-presentation-tensor-products.md)
- [The scalar comparison is the product comparison followed by unit maps](product-and-scalar-power-comparison.md)
- [Scalar-power bijections characterize finite presentation](scalar-power-bijection-finite-presentation.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206), 059K(1)⇔(2). The complete source passage and the explicit deduction above supply the proof.

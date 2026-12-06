# Scalar-power bijections characterize finite presentation

For a commutative ring $R$, an $R$-module $M$ is finitely presented if and only if $\chi_M^A$ is bijective for every set $A$.

## Proof sketch

The forward direction follows from the result that finite presentations commute with products under tensor and the scalar/unit bridge. Conversely surjectivity of the powers gives finite generation. Choose $q:R^n\to M$ surjective. The kernel-lift lemma gives surjectivity of every $\chi_{\ker q}^A$, so the diagonal test makes $\ker q$ finitely generated. Apply the finite-free quotient theorem and its interpretation as ordinary finite presentation. No projectivity of $M$ or $\ker q$ is used.

## Depends on

- [The scalar-power tensor comparison](scalar-power-tensor-comparison.md)
- [Kernel presentation agrees with finite free presentation over a ring](kernel-presentation-and-finite-free-ladder.md)

## Proof depends on

- [Finite presentations commute with products under tensor](../../finite-presentations-and-tensor-products/finite-presentation-tensor-products.md)
- [The scalar comparison is the product comparison followed by unit maps](product-and-scalar-power-comparison.md)
- [Scalar-power surjectivity characterizes finite generation](scalar-power-surjectivity-finite-generation.md)
- [Finite generation gives a finite free surjection](finite-free-surjection-from-finite-generation.md)
- [Injectivity of a quotient comparison gives a kernel lift](kernel-scalar-power-comparison-lift.md)
- [A finite free quotient with finite kernel is finitely presented](finite-free-quotient-kernel-presentation.md)

## Sources

- The Stacks Project, *Commutative Algebra*, source commit `4b53ec5fe12449b50e00511aadb90359d0e230b2` — [fixed source](https://github.com/stacks/stacks-project/blob/4b53ec5fe12449b50e00511aadb90359d0e230b2/algebra.tex#L21206), 059K.

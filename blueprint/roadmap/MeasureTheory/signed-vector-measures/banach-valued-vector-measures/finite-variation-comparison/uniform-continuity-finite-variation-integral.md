# Ordinary finite-variation integrals preserve uniform limits

For a real Banach-valued vector measure \(\mu\) of finite variation and \(f,g\in B_b(X;\mathbb R)\), the scalar-multiplication pairing integral J satisfies

$$\lVert J_\mu(f)-J_\mu(g)\rVert\le |\mu|(X)\lVert f-g\rVert_\infty.$$

Consequently uniform convergence of bounded measurable integrands implies norm convergence of their ordinary integrals.

## Proof outline

The two functions are ordinarily integrable. Subtract their integrals, then use the native integral bound for f−g and the scalar pairing, whose norm is at most1 even when the target is zero.

## Depends on

- [Pointwise bounded real measurable functions](../bounded-bartle-integration/bounded-real-measurable-functions.md)
- [Finite variation of a vector measure](../measure-variation/finite-variation.md)
- [The totalized integral against a vector measure](vector-measure-pairing-integral.md)

## Proof depends on

- [Finite variation makes bounded real integrands ordinarily integrable](bounded-integrable-finite-variation.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Integral.lean). integral_sub and norm_integral_le_of_norm_le_const, lines432–436 and779–800.

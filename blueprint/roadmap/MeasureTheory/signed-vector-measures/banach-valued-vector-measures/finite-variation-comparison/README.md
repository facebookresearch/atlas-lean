# Ordinary finite-variation integral comparison

For a real Banach-valued vector measure \(\mu\) of finite variation and \(f,g\in B_b(X;\mathbb R)\), the scalar-multiplication pairing integral J satisfies

$$\lVert J_\mu(f)-J_\mu(g)\rVert\le |\mu|(X)\lVert f-g\rVert_\infty.$$

Consequently uniform convergence of bounded measurable integrands implies norm convergence of their ordinary integrals.

## Idea

Finite total variation controls ordinary scalar-pairing integrals; uniform simple approximation identifies them with the bounded Bartle construction.

## Statements

- [Ordinary finite-variation integrals preserve uniform limits](uniform-continuity-finite-variation-integral.md)
- [The totalized integral against a vector measure](vector-measure-pairing-integral.md)
- [Vector pairing integration of a scalar indicator](pairing-integral-indicator.md)
- [Finite variation makes bounded real integrands ordinarily integrable](bounded-integrable-finite-variation.md)

## Sources

- The mathlib Community, mathlib4 at revision fc4f59e577feb1a4956671bc04ac18aaaf8cd842. [Source edition](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Integral.lean). integral_sub and norm_integral_le_of_norm_le_const, lines432–436 and779–800.

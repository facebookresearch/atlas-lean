# Exists unique global solution and equilibrium

The mean-field microtubule model has a unique global forward solution for
each interior initial state, its closed physical box is forward invariant
(also for boundary initial states and solutions on finite time intervals),
and it has exactly one interior equilibrium.

The parameters satisfy `0 < count`, `count < tubulin` (the source's `T̃ > N ℓ₀` with `ℓ₀ = 1`),
`0 < halfSaturation`, `0 < growth i`, `0 < shrink i` and `0 < rescue i` for both ends,
`rescue 0 = 1`, `0 < minimumCatastrophe < catastrophe i` for both ends, and `0 ≤ strength`.

The shape function `φ` is continuous and non-decreasing, and locally Lipschitz on [0, ∞), with
`φ 0 = -1`, `φ 1 = 0`, and derivative `1` at `1`. The remaining assumptions on `φ` and `ψ` are those
of Definitions 2.1 and 3.1. Here “increasing” for `ψ` is read strictly, as in the positive-shrinkage
argument of Proposition 3.3. The local Lipschitz condition on `φ` is an assumption of this
statement; Definition 2.1 does not include it. No Weibull specialization is imposed.

## Sources

- Anna C. Nelson, Melissa M. Rolls, Maria-Veronica Ciocanel, Scott A. McKinley, “Minimal Mechanisms of Microtubule Length Regulation in Living Cells”, Bulletin of Mathematical Biology 86 (2024), 58, https://doi.org/10.1007/s11538-024-01279-z; arXiv:2310.13666, Definitions 2.1, 3.1 and 3.2 and Proposition 3.3, https://doi.org/10.48550/arXiv.2310.13666.

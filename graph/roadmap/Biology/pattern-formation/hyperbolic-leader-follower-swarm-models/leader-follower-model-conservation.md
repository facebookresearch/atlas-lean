# Mass conservation in the hyperbolic leader–follower swarm model

Let `p` be admissible parameters (`Admissible p`) and let `d` solve the hyperbolic
leader–follower model on a ring of length `L > 0` over `[0, T]` for any real `T` (no `T > 0` premise is needed: `[0, T]` is empty for `T < 0` and a singleton at `T = 0`)
(`IsSolution p d L T`). Then the follower mass `∫₀ᴸ (u₊ + u₋) dx` and the leader mass
`∫₀ᴸ (v₊ + v₋) dx` are separately constant on `[0,T]`. The turning rate
`λ₁ + λ₂ (1/2 + 1/2 tanh(y − y₀))` is monotone in `y`. When `α₊ = α₋ = 1`,
follower alignment weights followers and leaders equally at every position and time
in `[0,T]`, for each direction.

The statement uses a classical solution class with nonnegative periodic densities,
joint continuity on the closed time interval, spatial differentiability and jointly
continuous time derivatives in its interior, and explicit integrability of the nonlocal
integrands and kernels. These analytic conditions are supplied for the periodic
conservation formulation; no existence or uniqueness result is asserted. The kernels
are allowed to be general nonnegative integrable kernels rather than only the source's
translated Gaussians.

## Sources

- S. Bernardi, R. Eftimie, K. J. Painter, "Leadership through influence: what mechanisms allow leaders to steer a swarm?", Bulletin of Mathematical Biology (2021), Sect. 2 (turning response), Sect. 2.1 (equal conspicuousness weights), Sect. 2.4 (conservation), Eqs. (1)–(6), (9)–(10) and Table 1. https://doi.org/10.1007/s11538-021-00901-8

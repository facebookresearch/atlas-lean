# Is Solution

`d` solves the leader–follower model with nonlocal turning of Bernardi, Eftimie and
Painter (2021), Eq. (1), on a ring of length `L` over the time interval `[0,T]`. Each of
`u₊, u₋, v₊, v₋` is a classical density (`IsClassicalDensity L T`). The repulsion,
attraction and follower-alignment integrands are integrable on `(0, ∞)` at every position
for `t ∈ [0,T]`. At every position, for `0 < t < T`, the transport equations are
`∂ₜu₊ + γ ∂ₓu₊ = −λ^{u₊} u₊ + λ^{u₋} u₋`,
`∂ₜu₋ − γ ∂ₓu₋ = λ^{u₊} u₊ − λ^{u₋} u₋`,
`∂ₜv₊ + β₊ ∂ₓv₊ = −λ^{v₊} v₊ + λ^{v₋} v₋` and
`∂ₜv₋ − β₋ ∂ₓv₋ = λ^{v₊} v₊ − λ^{v₋} v₋`.
Each turning rate is `λ₁ + λ₂ (1/2 + 1/2 tanh(y − y₀))` of a signal `y`, the sum of
a repulsion, an attraction and an alignment term. Repulsion is
`q_r ∫₀^∞ K_r(s) (N(x ± s) − N(x ∓ s)) ds` and attraction is
`−q_a ∫₀^∞ K_a(s) (N(x ± s) − N(x ∓ s)) ds`, where
`N = u₊ + u₋ + v₊ + v₋` is the total density. Follower alignment is
`q_l ∫₀^∞ K_l(s) (u∓(x ± s) + α∓ v∓(x ± s) − u±(x ∓ s) − α± v±(x ∓ s)) ds`,
and leader alignment is the constant `∓ 2 q_l ε ∫₀^∞ K_l(s) ds`.
The orientation bias `ε` enters leader alignment, the direction-dependent speeds `β±`
enter leader transport, and the conspicuousness weights `α±` enter follower alignment.
No initial condition, continuity law or mass conservation is assumed. The source's kernels
are translated Gaussians (Eq. (8)); this predicate permits general kernels subject to its
integrability conditions, with sign and kernel-integrability conditions in `Admissible`.

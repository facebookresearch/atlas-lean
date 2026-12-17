# Is Solution

Solutions of Volz's equations on `t ≥ 0`: for every `t ≥ 0`, `θ(t) ∈ (0, 1]`;
`p_I(t), p_S(t) ∈ [0, 1]` with `p_I + p_S ≤ 1`; `S(t), I(t) ∈ [0, 1]` with `S + I ≤ 1`;
`S(t) = g(θ(t))`, where `g(x) = ∑_k p_k x^k` is the generating function of `ν`; and, with right
derivatives at `t = 0`, `θ' = -r p_I θ`, `p_I' = infectiousRhs ν r μ θ p_S p_I`,
`p_S' = r p_S p_I (1 - θ g₂(θ) / g₁(θ))` and `I' = r p_I θ g₁(θ) - μ I`, where `g_j` is
`factorialPgf ν j` and division by zero is read as `0`. A positive mean degree, which keeps `g₁(θ)`
positive, is a hypothesis of `volz_equations`, not part of this predicate. Volz (2008), as Miller
(2011, Section 3.1) restates it, states the system for probabilities `θ ∈ (0, 1]`.

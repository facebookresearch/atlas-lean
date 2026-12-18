# One Step

One correction step `η - A⁻¹ Ψ_n(η)`, where `A` is either the score derivative
`∂Ψ_n/∂η (η)` (the empirical Newton step) or `G_n(η)` (the Gauss–Newton step); when `A` is
singular, `A⁻¹` is taken to be `0`, so the step returns `η`.

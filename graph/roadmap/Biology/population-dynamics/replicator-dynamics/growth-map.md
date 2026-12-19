# Collective growth map

Two particle types, red `0` and blue `1`, grow inside a collective
according to the competitive Lotka–Volterra system
`N₀' = r₀ N₀ (1 - a₀₀ N₀ - a₀₁ N₁)`, `N₁' = r₁ N₁ (1 - a₁₀ N₀ - a₁₁ N₁)`,
which is the generalized Lotka–Volterra field `lvField r M` with `Mᵢⱼ = -rᵢ aᵢⱼ`
(`interaction r a`). For a colour `φ`, a growth time `T` and a bottleneck size `B`,
`growthMap r a φ T B = N₀(T) / (N₀(T) + N₁(T))`, with `x/0` read as `0`, where
`N = solution r a (B φ, B (1 - φ))` is a solution of this system on `[0, ∞)` with
`N₀(0) = B φ` and `N₁(0) = B (1 - φ)`, chosen when one exists, and the constant initial value
otherwise. For `rᵢ > 0`, `aᵢⱼ ≥ 0`, `B > 0`, `φ ∈ [0, 1]` and `T ≥ 0`, it is the colour, the
fraction of red particles, at time `T`.

## Sources

- introduced here, for the growth function `G_θ(φ, T, B)` of G. Doulcier, A. Lambert, S. De Monte and P. B. Rainey, *Eco-evolutionary dynamics of nested Darwinian populations and the emergence of community-level heredity*, eLife 9 (2020) e53433 (the version read: PubMed Central PMC7440921), Appendix 2, Equation 1 and the definition of the growth function, which are stated there for `rᵢ ≥ 0`, `aᵢⱼ ≥ 0`, `B, T > 0` and the scaling factor `K = 1`.

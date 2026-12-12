# Limit law of the centred target hitting time

Let `M` be a model whose type graph is
acyclic, whose root is not the target, whose root fitness is positive, `λ > 0`, and in which
every type other than the root and the target is less fit than the root, `λ(x) < λ`. Start from
`z` root cells. Let `s_k → 0` be target seeding rates such that the total target weight `φ_N` of
`M.withSeeding s_k` (the model with `ν(x, N) = s_k(x)` and all other rates unchanged) is
positive for every `k`, and let `μ_k` and `T_k` be its centring and target hitting time. Then for
every real `t`,

$$P\big(T_k > \mu_k + t\big) \to
  \Big(\frac{\lambda/\alpha}{1 + e^{\lambda t}} + \frac{\beta}{\alpha}\Big)^z,$$

with the root's `α`, `β` and `λ = α - β`. The event is written `ENNReal.ofReal (μ_k + t) < T_k`
in `ℝ≥0∞`, which is `T_k > μ_k + t` when `μ_k + t ≥ 0`; this holds for all large `k`, since
`μ_k → ∞` (`Model.tendsto_centring_withSeeding`).

## Sources

- M. D. Nicholson, T. Antal, "Competing evolutionary paths in growing populations with applications to multidrug resistance", *PLoS Computational Biology* 15(4) (2019) e1006866, Theorem 1, equation (4).

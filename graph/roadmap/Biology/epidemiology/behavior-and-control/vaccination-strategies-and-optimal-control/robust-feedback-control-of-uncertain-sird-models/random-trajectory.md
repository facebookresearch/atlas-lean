# Random trajectory under linear feedback

For random rate sequences
`δ v d : ℕ → Ω → ℝ`, a gain `K` and initial counts `S₀`, `I₀`,
`randomTrajectory δ v d K S₀ I₀ k ω` is the state on day `k` of
`trajectory (fun j => δ j ω) (fun j => v j ω) (fun j => d j ω) K S₀ I₀`.

## Sources

- C.-H. Hsieh, "On control of epidemics with application to COVID-19", arXiv:2011.00790 (2020), Section 2.1, Eq. (1), and Section 3.6. https://doi.org/10.48550/arXiv.2011.00790

# Frequency Field

The random field of derived-allele frequencies at time `t` of a configuration `η` of
arrivals `(s, ω)`: the image of `η` under `(s, ω) ↦ X (max (t - s) 0) ω`, the subtraction being
truncated at `0` (`Real.toNNReal`), as `X` is indexed by `ℝ≥0`. For an arrival at `s ≤ t` this
is `X (t - s) ω`, the frequency at time `t` of the mutation that arrived at `s` with frequency
path `X · ω`; for every `M`, `ν` and s-finite `μ`, `arrivalIntensity M ν t μ` charges no arrival
time outside `[0, t]` (`arrivalIntensity_compl_Icc`).

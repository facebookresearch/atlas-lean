# Twice continuously differentiable control-to-state map of the tumour model

Under
`Model.Assumptions` there is a map `S : L^∞(Q)² → L^∞(Q)³` such that, for every control `u`, `S u`
is (the class of) a strong solution for `u`; `S` is twice continuously Fréchet differentiable;
for every `ū`, every direction `k` and every strong solution `(μ̄, φ̄, σ̄)` for `ū`, the linearized
system in the direction `k` has a solution and every solution of it represents `DS(ū)[k]`; and
for all directions `h, k` with linearized solutions, the bilinearized system has a solution and
every solution of it represents `D²S(ū)[k][h]`.

## Sources

- P. Colli, A. Signori and J. Sprekels, arXiv:2009.07574, Lemma 4.1, Theorems 4.4, 4.7 and 4.8 (stated there with values in the space `𝒴` of (4.2), which embeds continuously into `L^∞(Q)³`).

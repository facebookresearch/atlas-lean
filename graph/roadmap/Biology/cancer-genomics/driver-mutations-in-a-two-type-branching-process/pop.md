# Wave populations

`pop R k t ω = Z_k^*(t)`. For `ω = (v, e, ξ)`,
`Z_0^*(t) = v e^{λ_0 t}`, and `Z_{k+1}^*(t) = ∑_n waveCloneSize R (k + 1) s_n (ξ (k + 1, n)) t` with
`s_n = mutationTime u_{k+1} Z_k^* Γ_n` and `Γ_n = e (k + 1, 0) + ⋯ + e (k + 1, n)`; the `tsum`
is `0` when the family is not summable.

## Sources

- R. Durrett, Ann. Appl. Probab. 23(1) (2013), arXiv:1302.2742, Section 1.2 (`Z_0^*(t) = V_0 e^{λ_0 t}` for `t ∈ (-∞, ∞)`).

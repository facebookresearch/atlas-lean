# Natal dispersal model: patch fitness

For real functions `s f m : ι → ℝ → ℝ`, a patch
`i : ι` and a real `x`, `patchFitness s f m i x = s i x * f i x / m i x`, with division by `0`
read as `0`, so that the value is `0` when `m i x = 0`.

The source's version: Cantrell, Cosner, Lou and Schreiber define `g_i` on their state space `S`
(`[0, ∞)` for densities, `[0, 1]` for occupancy frequencies), for continuous, positive `s_i`,
`f_i` and `m_i`, with `s_i` and `f_i` non-increasing and `m_i` non-decreasing (their (A2)).

## Sources

- Cantrell, Cosner, Lou and Schreiber, arXiv:1608.08314v2, Section 2.1, equation (2.2).

# Event rates

At a state `z`, the death `(σ, none)` has rate
`max 0 (deathRate p z.2 σ) * z.1 σ` and the division `(σ, some A)` has rate
`max 0 (birthRate p z.2 σ * mutProb p A) * z.1 σ`, the factor before `z.1 σ` being clamped
at `0` by `max 0`.

## Sources

- I. Bozic, J. G. Reiter, B. Allen, T. Antal, K. Chatterjee, P. Shah et al., "Evolutionary dynamics of cancer in response to targeted combination therapy", *eLife* 2 (2013), e00747, Materials and methods, "Model".

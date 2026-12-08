# Infection Matrix

New-infection matrix `F` of the SARIIqSq model at `S/N = 1`, with infected compartments
ordered `(A, I, I_q)`: `F = !![0, βs * (1 - ρs) * εs, 0; 0, 0, 0; 0, βs * ρs * εs, 0]`, where
`βs` is the transmission probability per contact, `εs` the contact rate and `ρs` the traced
fraction of exposed contacts. Only `I` generates infections: untraced infected contacts enter
`A`, and traced infected contacts enter `I_q` directly.

## Sources

- K. Sarkar, S. Khajanchi and J. J. Nieto, "Modeling and forecasting the COVID-19 pandemic in India", Chaos, Solitons & Fractals (2020), Section 2.1, https://doi.org/10.1016/j.chaos.2020.110049 (PMCID: PMC7321056).

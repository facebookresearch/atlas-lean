# Susceptible Count

The sum over controlled regions of the susceptible fraction after vaccination and one SIRD step:
`∑_{i ∈ V} S_i'`, where `S'` is the susceptible part of `sirdStep` applied to
`(vaccinated V S η x, I, R)`. It is the integrand of the allocation objective of Rey, Hammad and
Saberi (arXiv:2109.10004, Eq. (7)), with the random efficiencies replaced by `η`.

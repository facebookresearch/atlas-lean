# Transmission Divergence Law

The mixed-Poisson law of the transmission divergence: the generation-time law `W` mixed over
the Poisson kernel `g ↦ Poisson(L * M * g)`, with genome length `L` and per-site per-day
mutation rate `M`.
The theorem `transmission_divergence_mixed_poisson` states that it is the marginal law of
`K` when `K | G ~ Poisson(L * M * G)` and `G ~ W`.

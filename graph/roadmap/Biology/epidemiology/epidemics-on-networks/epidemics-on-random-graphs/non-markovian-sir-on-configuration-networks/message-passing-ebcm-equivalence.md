# Equivalence and exactness of the message-passing and edge-based compartmental models

Let `p` be a degree law with finite positive mean, `z ∈ [0, 1]` the initially susceptible
fraction, and `τ`, `q` probability densities of the transmission delay and the infectious
duration on `[0, ∞)`, and let `μ` be a probability measure carrying the marks of a rooted tree
with the law `IsConfigurationTreeLaw μ M p z τ q`. Then a greatest bounded message-passing
solution (`IsMP`) and a greatest bounded EBCM solution (`IsEBCM`) exist. For any two such
solutions, for all `t ≥ 0`, `Θ t = H t` and the two models' `S`, `I` and `R` agree, and
`Θ t` is the probability that the cavity attempt time of vertex `[0]` exceeds `t`, `S t` the
probability that the root's infection time exceeds `t`, `I t` the probability that the root
is infected by time `t` and not yet recovered, and `R t` the probability that the root has
recovered by time `t`.

## Sources

- N. Sherborne, J. C. Miller, K. B. Blyuss and I. Z. Kiss, "Mean-field models for non-Markovian epidemics on networks", Journal of Mathematical Biology 76 (2018), 755–778, Section 2, Theorem 1, https://doi.org/10.1007/s00285-017-1155-0; B. Karrer and M. E. J. Newman, "Message passing approach for general epidemic models", Physical Review E 82 (2010), 016101, https://doi.org/10.1103/PhysRevE.82.016101. Theorem 1 states that the two models give identical trajectories; the sources do not prove the existence clauses or the characterization by greatest bounded solutions.

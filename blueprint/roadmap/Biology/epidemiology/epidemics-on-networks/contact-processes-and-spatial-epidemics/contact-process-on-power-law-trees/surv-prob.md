# Surv Prob

The (annealed) survival probability `P^T_surv(λ)` of the contact process with infection
rate `lam`, started from only the root infected, on the truncated (`imm = false`) or
immunised (`imm = true`) Galton–Watson tree with offspring counts `ξ`, threshold `T`,
arrow clocks `arrT` and recovery clocks `recT`: the `P`-probability that infinitely many
vertices are ever infected. `P.real` takes values in `[0, 1]` for a probability
measure.

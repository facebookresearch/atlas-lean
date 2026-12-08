# Exclusion Approx

Finite-generation exclusion at infection time `t`: `1` for `n = 0`; for `n + 1` it is `1`
when `Tobs ≤ t` and otherwise `(1 - samplingBefore π σ Tobs t) * ∑' k, nbPmf R r k *
generationAverage γ (exclusionApprox R r π γ σ Tobs n) t ^ k`. It encodes no sample by the
cutoff `Tobs` in the first `n` generations: at depth `n`, cases and their descendants are
unexamined, rather than required to have no offspring.

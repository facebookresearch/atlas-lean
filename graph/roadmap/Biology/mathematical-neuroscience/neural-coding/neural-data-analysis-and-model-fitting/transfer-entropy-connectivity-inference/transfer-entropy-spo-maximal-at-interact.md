# Transfer Entropy SPO maximal at interaction Delay

For measurable processes with finite delay dimensions `dx, dy : ℕ` (possibly `0`) and a single positive
interaction delay `δ`, self-prediction-optimal transfer entropy is largest at `δ` among positive
integer source lags. Thus `δ` is a maximizer, and a unique maximizer recovers `δ`.

Observation spaces are standard Borel, including real-valued observations; state dimensions
are finite but observation alphabets need not be finite. Conditional mutual information uses
regular conditional laws and KL divergence in nats, allowing infinite values. All joint laws
come from the same probability space.

The single-delay hypothesis states that, given the source state at `t - δ` and the target state
at `t - 1`, the target sample is conditionally independent of every finite selection of source
samples strictly before `t`. No independence or absence of coupling from `Y` back to `X` is
assumed.

Wibral et al. state Theorem 1 for two coupled systems with a single interaction delay `δ` in their
causal graph: the self-prediction-optimal transfer entropy is maximal when the delay parameter `u`
equals `δ`. Their proof derives this from a d-separation in that graph; the statement here assumes
the corresponding conditional independence instead of the causal graph.

## Sources

- M. Wibral et al., "Measuring information-transfer delays", PLoS ONE 8(2) (2013), e55809, Theorem 1 and Methods, Eqs. (6)–(12), https://doi.org/10.1371/journal.pone.0055809; T. Schreiber, "Measuring information transfer", Physical Review Letters 85 (2000), 461–464, https://doi.org/10.1103/PhysRevLett.85.461.

The theorem proved here derives the delay maximality directly from the single-delay conditional independence hypothesis and `δ > 0`, without requiring `dx > 0`, `dy > 0`, joint stationarity, or own-future state sufficiency.

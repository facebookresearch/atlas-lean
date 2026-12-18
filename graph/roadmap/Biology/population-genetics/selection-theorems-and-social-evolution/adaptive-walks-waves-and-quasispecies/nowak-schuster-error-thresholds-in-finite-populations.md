# Nowak–Schuster error thresholds of replication in finite populations

In a finite population the master sequence of a quasispecies can be lost not only by error accumulation but also by random fluctuations; Nowak and Schuster showed that replication must therefore be more accurate than in an infinite population, the error threshold exceeding the infinite-population value by a term of order $1/\sqrt N$.

Consider Nowak and Schuster's birth-and-death model of an asexually replicating population of $N$ sequences on a single-peak landscape, in which the master sequence replicates with relative rate $\sigma > 1$ and is copied without error with probability $Q$, with no back mutation. In the infinite population the master sequence is maintained at equilibrium if and only if $Q > 1/\sigma$.

**Theorem (Nowak and Schuster, 1989).** Nowak and Schuster's threshold analysis of this model, checked by numerical simulation, reports an analytical expression for the error threshold of a population of size $N$, a minimal copying accuracy $Q_{\min}(N)$, and that this expression can be expanded in powers of $N^{-1/2}$, with the infinite-population value as leading term and a positive first correction:

$$
Q_{\min}(N) \approx \frac1\sigma + a_1N^{-1/2}, \qquad a_1 > 0 \qquad (N \text{ large}).
$$

Thus, in their analysis, replication in finite populations must be more accurate than in infinite ones, because the master sequence can be lost by random fluctuations as well as by accumulation of errors. This is a report of the source's threshold analysis; $Q_{\min}(N)$ is the quantity defined by the authors' expression and is not claimed here to be a sharp boundary for persistence or for the time to loss. Once the master sequence is lost, the population accumulates mutations as under Muller's ratchet.

## Depends on

- [Interior equilibrium of the master-sequence frequency](../../../population-dynamics/eigen-s-quasispecies-error-threshold/master-equilibrium.md)

## Proof depends on

- [Interior equilibrium of the master-sequence frequency](../../../population-dynamics/eigen-s-quasispecies-error-threshold/master-equilibrium.md)
- [Almost-sure repeated clicking of a finite mutation ratchet](../../mutation-selection-balance/muller-s-ratchet-model-and-almost-sure-clicking.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Single-peak quasispecies model and its infinite-population error threshold.
2. Birth-and-death model of a finite population and the analytical threshold expression.
3. Expansion of the threshold in powers of $N^{-1/2}$ and its positive first correction.

## Sources

- [M. Nowak and P. Schuster, *Error thresholds of replication in finite populations: mutation frequencies and the onset of Muller's ratchet*, J. Theor. Biol. 137 (1989), 375–395](https://doi.org/10.1016/s0022-5193%2889%2980036-0)

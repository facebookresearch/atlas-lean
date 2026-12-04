# Termination of the transition-count sweep

For a hidden Markov model with a finite set of
states and transition weights $T$ in a commutative semiring, states $i, j$ and a pair $(f, t)$
of functions on the states, the result is the pair

$$\Bigl(\sum_{n} f(n)\, T_{n,\mathrm{End}},\ \sum_{n} t(n)\, T_{n,\mathrm{End}} +
  [j = \mathrm{End}]\, f(i)\, T_{i,\mathrm{End}}\Bigr).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, Eq. (4).

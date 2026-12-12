# Termination for the transition-count path sum of a sequence

For a hidden Markov model
with a finite set of states and transition weights $T$ in a commutative semiring, letters
$x_1, x_2, \dots$, $L \in \mathbb{N}$ and states $i, j$,

$$t_{i,j}(X) = \sum_{n} t_{i,j}(X_L, n)\, T_{n,\mathrm{End}} +
  [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}}.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, Eq. (4).

# Termination for the emission-count path sum of a sequence

For a hidden Markov model
with a finite set of states and transition weights $T$ in a commutative semiring, letters
$x_1, x_2, \dots$, $L \in \mathbb{N}$, a state $i$ and a letter $y$,

$$e_i(y, X) = \sum_{n} e_i(y, X_L, n)\, T_{n,\mathrm{End}}.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 2, the termination step, Eq. (7).

# Termination of the forward algorithm with an end state

For a hidden Markov model with a
finite set of states and transition weights $T$ in a commutative semiring, letters $x_1, x_2, \dots$
and $L \in \mathbb{N}$, the total weight of $X = x_1 \cdots x_L$ is

$$P(X) = \sum_{n} f(X_L, n)\, T_{n,\mathrm{End}}.$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and backward algorithm", the termination of the forward algorithm, and Theorem 1, Eq. (4).

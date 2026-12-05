# The forward sweep computes the transition-count path sum of a sequence

For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, states $i, j$ and $L \in \mathbb{N}$, the termination of the
transition-count sweep at $L$ is the pair $(P(X), t_{i,j}(X))$ for $X = x_1 \cdots x_L$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 1, Eqs. (3)–(4).

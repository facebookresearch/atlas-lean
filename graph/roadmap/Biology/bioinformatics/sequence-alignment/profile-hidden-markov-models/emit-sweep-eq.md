# The emission-count sweep keeps the forward values and path sums

For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, a state $i$, a letter $y$ and $k \in \mathbb{N}$, the value of the
emission-count sweep at $k$ is the pair of functions $m \mapsto f(X_k, m)$ and
$m \mapsto e_i(y, X_k, m)$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 2.

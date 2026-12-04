# The forward sweep computes the emission-count path sum of a sequence

For a hidden
Markov model with a finite set of states and weights in a commutative semiring, letters
$x_1, x_2, \dots$, a state $i$, a letter $y$ and $L \in \mathbb{N}$, the termination of the
emission-count sweep at $L$ is the pair $(P(X), e_i(y, X))$ for $X = x_1 \cdots x_L$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", Theorem 2, Eq. (7).

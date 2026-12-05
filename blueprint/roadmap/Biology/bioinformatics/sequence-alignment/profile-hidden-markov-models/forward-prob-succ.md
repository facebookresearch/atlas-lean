# Forward recursion with a start state

For a hidden Markov model with a finite set of
states, transition weights $T$ and emission weights $E$ in a commutative semiring, letters
$x_1, x_2, \dots$, $k \in \mathbb{N}$ and a state $m$,

$$f(X_{k+1}, m) = \sum_{n} f(X_k, n)\, T_{n,m}\, E_m(x_{k+1}).$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and backward algorithm", the recursion of the forward algorithm, and Theorem 1, Eq. (3).

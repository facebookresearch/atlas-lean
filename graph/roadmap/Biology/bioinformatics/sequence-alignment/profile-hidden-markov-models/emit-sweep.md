# Forward-only emission-count sweep

For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), a state $i$ and a letter $y$, the sweep starts from the pair $(f_0, e_0)$ with
$f_0(m) = [m = \mathrm{Start}]$ and $e_0 = 0$, and its value at $k + 1$ is `emitStep` with the
letter $x_{k+1}$ applied to its value at $k$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", the algorithm of Theorem 2 (initialisation and recursion).

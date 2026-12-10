# Forward values of a hidden Markov model with start and end states

For a hidden Markov model
with a finite set of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the
value `x 0` is not used), $k \in \mathbb{N}$ and a state $l$, the forward value $f(X_k, l)$ (the
forward probability of the source) is the sum of the weights $p_k(z)$ over the state paths
$z = (z_0, \dots, z_k)$ with $z_0$ the start state and $z_k = l$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training": $f(X_k, i)$ is the sum of probabilities of all state paths that finish in state $i$ at sequence position $k$.

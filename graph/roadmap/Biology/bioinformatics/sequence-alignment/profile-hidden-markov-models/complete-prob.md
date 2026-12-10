# Weight of a complete state path

For a hidden Markov model with transition weights $T$ and
emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), $L \in \mathbb{N}$ and $z = (z_0, \dots, z_{L+1})$, the weight of $z$ as a complete state
path for $x_1, \dots, x_L$ is

$$p_L(z_0, \dots, z_L)\, T_{z_L, z_{L+1}},$$

where $p_L$ is `pathProb`: the last transition reads no letter.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the forward and backward algorithm", the termination $P(X) = \sum_j f(X_L, j)\, T_{j,\mathrm{End}}$.

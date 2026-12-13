# Transition-count path sum of a sequence

For a hidden Markov model with a finite set of
states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not
used), $L \in \mathbb{N}$ and states $i, j$, the value $t_{i,j}(X)$ for $X = x_1 \cdots x_L$ is

$$t_{i,j}(X) = \sum_{z} w(z)\, n_{i,j}(z),$$

the sum running over the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start
state and $z_{L+1}$ the end state, where $w(z)$ is `completeProb` and $n_{i,j}(z)$ counts the
$i \to j$ transitions of $z$, the last one into the end state included.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm": $t_{i,j}(X)$ as the weighted sum of probabilities of state paths in Theorem 1.

# Emission-count path sum of a sequence

For a hidden Markov model with a finite set of states
and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is not used),
$L \in \mathbb{N}$, a state $i$ and a letter $y$, the value $e_i(y, X)$ for $X = x_1 \cdots x_L$ is

$$e_i(y, X) = \sum_{z} w(z)\, c_{i,y}(z_0, \dots, z_L),$$

the sum running over the complete state paths $z = (z_0, \dots, z_{L+1})$ with $z_0$ the start
state and $z_{L+1}$ the end state, where $w(z)$ is `completeProb` and $c_{i,y}$ counts the
readings of $y$ in $i$ at the positions $1, \dots, L$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm": $e_i(y, X)$ as the weighted sum of probabilities of state paths in Theorem 2.

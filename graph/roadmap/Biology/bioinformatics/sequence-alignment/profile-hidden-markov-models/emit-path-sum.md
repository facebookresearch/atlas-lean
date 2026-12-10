# Emission-count path sums ending in a state

For a hidden Markov model with a finite set
of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is
not used), states $i, l$, a letter $y$ and $k \in \mathbb{N}$,

$$e_i(y, X_k, l) = \sum_{z} p_k(z)\, c_{i,y}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_k)$ with $z_0$ the start state and
$z_k = l$, where $c_{i,y}(z)$ is the number of times $i$ reads $y$ along $z$ (`emitCount`).

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", the definition of $e_i(y, X_k, l)$ before Theorem 2.

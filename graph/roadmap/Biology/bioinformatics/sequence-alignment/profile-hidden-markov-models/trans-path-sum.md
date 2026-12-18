# Transition-count path sums ending in a state

For a hidden Markov model with a finite set
of states and weights in a commutative semiring, letters $x_1, x_2, \dots$ (the value `x 0` is
not used), states $i, j, l$ and $k \in \mathbb{N}$,

$$t_{i,j}(X_k, l) = \sum_{z} p_k(z)\, n_{i,j}(z),$$

the sum running over the state paths $z = (z_0, \dots, z_k)$ with $z_0$ the start state and
$z_k = l$, where $n_{i,j}(z)$ is the number of $i \to j$ transitions of $z$ (`transCount`).

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", the definition of $t_{i,j}(X_k, l)$ before Theorem 1.

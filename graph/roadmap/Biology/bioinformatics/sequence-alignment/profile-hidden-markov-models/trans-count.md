# Number of transitions between two states along a state path

For states $i, j$,
$k \in \mathbb{N}$ and a state path $z = (z_0, \dots, z_k)$, the number of $i \to j$
transitions of $z$ is

$$n_{i,j}(z) = \sum_{r=1}^{k} [z_{r-1} = i \wedge z_r = j].$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", the number of $i \to j$ transitions of a state path in Theorem 1.

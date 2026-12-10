# Number of readings of a letter in a state along a state path

For letters
$x_1, x_2, \dots$ (the value `x 0` is not used), a state $i$, a letter $y$, $k \in \mathbb{N}$ and
a state path $z = (z_0, \dots, z_k)$, the number of times $i$ reads $y$ along $z$ is

$$c_{i,y}(z) = \sum_{r=1}^{k} [z_r = i \wedge x_r = y].$$

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training using the new algorithm", the number of times state $i$ reads letter $y$ before Theorem 2.

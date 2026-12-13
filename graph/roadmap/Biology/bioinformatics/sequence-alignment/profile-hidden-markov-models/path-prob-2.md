# Weight of a state path for the first letters

For a hidden Markov model with transition
weights $T$ and emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$ (the value
`x 0` is not used), $k \in \mathbb{N}$ and a state path $z = (z_0, \dots, z_k)$, the weight of $z$
for $x_1, \dots, x_k$ is

$$p_k(z) = \prod_{r=1}^{k} T_{z_{r-1}, z_r}\, E_{z_r}(x_r),$$

the empty product $1$ for $k = 0$.

## Sources

- I. Miklós and I. M. Meyer, "A linear memory algorithm for Baum-Welch training", BMC Bioinformatics 6 (2005) 231, Methods and results, "Baum-Welch training", the probabilities of the state paths whose sum is the forward probability $f(X_k, i)$.

# Emission Sweep spec

For a finite state type and an alphabet both with decidable equality, a start/end HMM with
commutative-semiring weights, letters $x_1, x_2, \dots$, a state $i$, a letter $y$ and a length
$L$, the count column of the emission sweep at every prefix length $k$ and state $l$ is the sum
of $p_k(z)\, c_{i,y}(z)$ over the state paths $z = (z_0, \dots, z_k)$ with $z_0 = \mathrm{Start}$
and $z_k = l$, where $p_k(z)$ is the weight of $z$ and $c_{i,y}(z)$ the number of positions
$r \in \{1, \dots, k\}$ with $z_r = i$ and $x_r = y$, and the count of the finished sweep at $L$ is

$$\sum_{t=1}^{L} [x_t = y]\, f(X_t, i)\, b_L(t, i),$$

where $f(X_t, i)$ is the forward value (`forwardProb`) and $b_L$ the backward weight
(`backwardWeight`); the silent last transition into End contributes weight but no emission. No
positivity or normalization is required.

## Sources

- I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (2) and Theorem 2.

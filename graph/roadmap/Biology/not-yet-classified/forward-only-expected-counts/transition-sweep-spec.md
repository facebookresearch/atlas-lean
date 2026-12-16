# Transition Sweep spec

For a finite state type with decidable equality, a start/end HMM with transition weights $T$
and emission weights $E$ in a commutative semiring, letters $x_1, x_2, \dots$, states $i, j$ and a
length $L$, the count column of the transition sweep at every prefix length $k$ and state $l$ is
the sum of $p_k(z)\, n_{i,j}(z)$ over the state paths $z = (z_0, \dots, z_k)$ with
$z_0 = \mathrm{Start}$ and $z_k = l$, where $p_k(z)$ is the weight of $z$ and $n_{i,j}(z)$ its
number of $i \to j$ transitions, and the count of the finished sweep at $L$ is

$$\sum_{k=0}^{L-1} f(X_k, i)\, T_{i,j}\, E_j(x_{k+1})\, b_L(k+1, j)
  + [j = \mathrm{End}]\, f(X_L, i)\, T_{i,\mathrm{End}},$$

where $f(X_k, i)$ is the forward value (`forwardProb`) and $b_L$ the backward weight
(`backwardWeight`), which includes the silent last transition into End. No positivity or
normalization is required.

## Sources

- I. Miklós and I. M. Meyer, BMC Bioinformatics 6 (2005) 231, Eq. (1) and Theorem 1 (Eqs. (3)–(4)). Their Eq. (1) sums over $k = 1, \dots, L$ with backward values started at End; the form here, which also counts the transitions out of Start and writes the last transition into End separately, is derived here.

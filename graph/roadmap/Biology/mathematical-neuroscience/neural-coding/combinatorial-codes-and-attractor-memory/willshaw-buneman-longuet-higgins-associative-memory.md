# Willshaw-Buneman-Longuet-Higgins capacity of the non-holographic associative memory

In the Willshaw associative memory, binary synapses switched on by coactivity store sparse pattern pairs; recall never misses an active unit, and with the number of active units slightly above and asymptotic to $\log_2 N$ the stored information approaches $\ln 2$ bits per synapse.

Let $M \ge 1$ pairs $(x^\mu, y^\mu)$ of binary patterns in $\{0,1\}^N$ each have exactly $k$ active units, $1 \le k \le N$, chosen independently and uniformly, and set $J_{ij} = 1$ if $x^\mu_j = y^\mu_i = 1$ for some $\mu$ and $J_{ij} = 0$ otherwise. Recall of $y^\mu$ from $x^\mu$ outputs $\hat y_i = \Theta(\sum_j J_{ij} x^\mu_j - k)$ with $\Theta(0) = 1$. Information is measured in bits: a stored pair carries $\log_2 \binom{N}{k}$ bits about its output pattern.

**Theorem (Willshaw, Buneman and Longuet-Higgins, 1969).** Under the hypotheses above, recall reproduces every active unit of $y^\mu$ exactly, and the expected fraction of switched-on synapses is exactly

$$
\mathbb{E}\big[\, |\{(i,j) : J_{ij} = 1\}| / N^2 \,\big] = 1 - \Big(1 - \frac{k^2}{N^2}\Big)^{M} =: q_M .
$$

A unit outside $y^\mu$ responds spuriously only if all $k$ of its synapses from the active inputs are on; for $M = 1$ this never happens, and in the source's approximation that treats synapse states as independent its probability is $q_M^k$. Under that approximation, choose $q_M = 1/2$, i.e. $M \approx \ln 2 \cdot N^2/k^2$, and $k = k(N)$ with $k - \log_2 N \to \infty$ and $k/\log_2 N \to 1$. Then the expected number of spurious units per recall, $N 2^{-k}$, tends to zero, and since $\log_2 \binom{N}{k} = k \log_2 N\,(1 + o(1))$ the stored information satisfies $M \log_2 \binom{N}{k} / N^2 \to \ln 2$ bits per synapse; for $k/\log_2 N \to \beta \ge 1$ the limit is $(\ln 2)/\beta$.

## Depends on

None.

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Chebyshev's inequality](../../../../Probability/moments/chebyshev-s-inequality/meas-ge-le-variance-div-sq.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Clipped Hebbian storage, exactness of recall for active units and the expected occupancy q_M.
2. Spurious-unit probability: zero for one stored pair, q_M^k in the independence approximation, and its dependence on M and k.
3. Choice q_M = 1/2 with k - log_2 N -> infinity and the ln 2 bits per synapse limit.

## Sources

- [D. J. Willshaw, O. P. Buneman and H. C. Longuet-Higgins, *Non-holographic associative memory*, Nature 222 (1969), 960-962](https://doi.org/10.1038/222960a0)

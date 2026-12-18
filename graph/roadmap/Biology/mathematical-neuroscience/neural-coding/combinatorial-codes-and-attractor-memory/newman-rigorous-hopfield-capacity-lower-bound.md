# Newman rigorous lower bound on Hopfield storage capacity

For the Hebbian Hopfield network with $p = \alpha N$ random patterns, large-deviation estimates prove that for $\alpha \le 0.056$ every stored pattern is surrounded by an energy barrier, so patterns are retrieved with macroscopic basins with high probability.

Let $\xi^1, \dots, \xi^p$ be independent uniform patterns in $\{-1, 1\}^N$, $p = \lfloor \alpha N \rfloor$, with Hebbian couplings $J_{ij} = N^{-1} \sum_\mu \xi^\mu_i \xi^\mu_j$ ($i \ne j$), $J_{ii} = 0$, and energy $H(s) = -\frac{1}{2} \sum_{i \ne j} J_{ij} s_i s_j$. Let $S_\delta(\xi)$ be the Hamming sphere of radius $\lfloor \delta N \rfloor$ around $\xi$.

**Theorem (Newman, 1988).** Under the hypotheses above, for every $\alpha \le 0.056$ there are $0 < \delta_1 < \delta_2 < 1/2$ and $\epsilon > 0$ such that, with probability tending to one as $N \to \infty$, for every $\mu$

$$
\min_{s \in S_{\delta_2}(\xi^\mu)} H(s) \ge \min_{d(s, \xi^\mu) \le \delta_1 N} H(s) + \epsilon N ,
$$

so each pattern lies in a Hamming ball containing a local energy minimum separated from the boundary sphere by a barrier of order $N$, and asynchronous zero-temperature dynamics started near a pattern stays near it.

## Depends on

None.

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Cramér's theorem in ℝᵈ](../../../../Probability/large-deviations/cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Energy function of the Hebbian network and Hamming spheres around patterns.
2. Large-deviation bounds on the energy on the boundary sphere uniformly over patterns.
3. Existence of barriers for alpha up to 0.056.

## Sources

- [C. M. Newman, *Memory capacity in neural network models: rigorous lower bounds*, Neural Networks 1 (1988), 223-238](<https://doi.org/10.1016/0893-6080(88)90028-7>)

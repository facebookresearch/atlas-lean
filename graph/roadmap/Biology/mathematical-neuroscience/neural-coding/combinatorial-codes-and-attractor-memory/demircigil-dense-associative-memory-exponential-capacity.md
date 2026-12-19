# Demircigil-Heusel-Lowe-Upgang-Vermet exponential capacity of dense associative memory

A dense associative memory with exponential interaction energy stores exponentially many random patterns in the number of neurons as fixed points with macroscopic basins; polynomial interactions of degree $n$ give capacity of order $N^{n-1}$.

Let $\xi^1, \dots, \xi^M$ be independent uniform patterns in $\{-1,1\}^N$ and let the energy be $E(\sigma) = -\sum_{\mu=1}^M F(\langle \xi^\mu, \sigma \rangle)$ with $F(x) = e^x$ or $F(x) = x^n$, $n \ge 2$. The asynchronous update sets $\sigma_i$ to the sign that lowers $E$. A pattern is retrieved from radius $\rho \in [0, 1/2)$ if one sweep of updates started from any configuration within Hamming distance $\rho N$ of it reaches it.

**Theorem (Demircigil, Heusel, Lowe, Upgang and Vermet, 2017).** Under the hypotheses above, for $F(x) = e^x$ and every $\rho \in [0, 1/2)$ there is $\alpha(\rho) > 0$ such that if

$$
M = \big\lfloor e^{\alpha N} \big\rfloor \quad \text{with} \quad \alpha < \alpha(\rho) ,
$$

then with probability tending to one every pattern is retrieved from radius $\rho$; for $F(x) = x^n$ the same holds with $M = c N^{n-1}$ for $c$ below an explicit constant, recovering the polynomial capacity of higher-order Hopfield models.

## Depends on

None.

## Proof depends on

- [Binary Hopfield associative memory network and Lyapunov energy](../../hopfield-networks/hopfield-energy-and-capacity/binary-hopfield-network-and-energy.md)
- [Cramér's theorem in ℝᵈ](../../../../Probability/large-deviations/cram-r-s-theorem/satisfies-ldp-empirical-mean-measure-vec.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Dense associative memory energy and update rule.
2. Large-deviation bounds on signal and cross-talk terms with exponential interactions.
3. Exponential and polynomial capacity theorems with basin radii.

## Sources

- [M. Demircigil, J. Heusel, M. Lowe, S. Upgang and F. Vermet, *On a model of associative memory with huge storage capacity*, J. Stat. Phys. 168 (2017), 288-299](https://doi.org/10.1007/s10955-017-1806-y)

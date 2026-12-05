# The least-core value is attained

Let $v$ be a normalized real worth game on a finite set $N$ of at least two players. For an efficient payoff vector $x$ write $\mu_v(x)$ for the maximum of $v(S)-\sum_{i\in S}x_i$ over proper nonempty coalitions $S$. There exists an efficient $x^*$ with $\mu_v(x^*)\le\mu_v(y)$ for every efficient $y$. Thus the least core is nonempty. Denote the minimum by $\varepsilon_0(v)$.

## Proof sketch

Choose an efficient $x^0$ (for example, divide the grand worth equally) and put $c=\mu_v(x^0)$. On the efficient sublevel set $\mu_v(x)\le c$, the singleton constraints imply $x_i\ge v(\{i\})-c$ for each $i$. Efficiency and the lower bounds for the other players then bound $x_i$ from above as well. Each singleton is proper because $|N|\ge2$. This nonempty sublevel set is closed and bounded in finite-dimensional real space, hence compact by Heine–Borel. A finite nonempty maximum of affine functions is continuous, so it attains its minimum there. Every point outside that sublevel has a larger value. With one player there is no proper nonempty coalition and no such maximum.

## Depends on

- [Least core and maximum excess](least-core.md)

## Proof depends on

- [Heine–Borel in finite-dimensional real space](../../../Topology/metric-spaces/heine-borel.md)

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack.
- Walter Rudin, *Principles of Mathematical Analysis*, 3rd ed. (1976), Theorems 2.41 and 4.16: compactness and attainment of extrema. See also [the compact minimum theorem in Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Topology/Order/Compact.lean#L255).

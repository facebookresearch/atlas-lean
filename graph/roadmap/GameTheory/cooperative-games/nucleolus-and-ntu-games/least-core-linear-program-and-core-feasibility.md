# Least-core linear program and core feasibility

Let $v$ be a normalized real worth game on a finite set $N$ with $|N|\ge2$, and let $\varepsilon_0(v)$ be its least-core value: the minimum, over the efficient payoff vectors $x$, of the [largest excess](largest-excess.md) $v(S)-\sum_{i\in S}x_i$ of a proper nonempty coalition $S$ ([this minimum is attained](the-least-core-value-is-attained.md)). Consider the linear program with unrestricted real variables $x_i$ and $t$:

$$
\min t \quad\text{subject to}\quad \sum_{i\in N}x_i=v(N),\qquad \sum_{i\in S}x_i+t\ge v(S)\quad(\varnothing\ne S\subsetneq N).
$$

1. Its optimal value is $\varepsilon_0(v)$, and it is attained: $\varepsilon_0(v)$ is the least $t$ of a feasible pair $(x,t)$.
2. Its optimal payoff vectors, the $x$ with $(x,\varepsilon_0(v))$ feasible, are exactly the [least core](least-core.md).
3. For any real $t$, the [strong $t$-core](strong-epsilon-core.md), the set of efficient payoff vectors at which every proper nonempty coalition has excess at most $t$, is nonempty if and only if $t\ge\varepsilon_0(v)$.
4. In particular the [core](../bondareva-shapley-theorem/is-core-allocation.md), the set of efficient payoff vectors $x$ with $\sum_{i\in S}x_i\ge v(S)$ for every coalition $S$, is nonempty if and only if $\varepsilon_0(v)\le0$.

## Sources

- [Benedek, Fliege and Nguyen, *Finding and verifying the nucleolus of cooperative games*](https://doi.org/10.1007/s10107-020-01527-9), Mathematical Programming 190 (2021), 135–170, §§1 and 2.1, pp. 136, 138: efficiency, excess, the minimax value and existence.
- [Li and Conitzer, *Cooperative Game Solution Concepts That Maximize Stability under Noise*](https://doi.org/10.1609/aaai.v29i1.9300), Definition 1, pp. 979–980: the uniform additive relaxation, including nonpositive slack. The sources define the least core as the relaxed core with the smallest slack for which it is nonempty; the description by the linear program and the criteria 3 and 4, for the least-core value as the minimum of the largest excess, are derived here.

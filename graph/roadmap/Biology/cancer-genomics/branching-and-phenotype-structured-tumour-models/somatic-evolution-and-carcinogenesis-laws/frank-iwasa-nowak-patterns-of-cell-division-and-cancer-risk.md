# Frank-Iwasa-Nowak theorem on patterns of cell division and the risk of cancer

For a tissue renewed through a lineage tree of cell divisions, the risk that a terminal cell accumulates $k$ mutations is $\sum_i \binom{\delta_i}{k}u^k$ to leading order, minimized by balanced trees of logarithmic depth.

Consider a lineage tree in which a stem cell produces $N \ge 2$ terminal (differentiated) cells by binary divisions, terminal cell $i$ lying at division depth $\delta_i$ (the number of divisions on its path from the stem cell), so that $\sum_i 2^{-\delta_i} \le 1$. At each division each cell independently acquires a given heritable mutation with probability $u$, mutations at $k$ specified loci being required for transformation.

**Theorem (Frank–Iwasa–Nowak 2003).** Under the hypotheses above the expected number of terminal cells carrying at least $k$ mutations satisfies, as $u \to 0$,

$$
\mathbb{E}[\#\text{terminal cells with} \ge k \text{ mutations}] = u^k\sum_{i=1}^{N} \binom{\delta_i}{k}\,(1 + O(u)) ,
$$

and among trees producing $N$ terminal cells the leading coefficient $\sum_i \binom{\delta_i}{k}$ is minimized by trees whose depths all equal $\lceil\log_2 N\rceil$ or $\lfloor\log_2 N\rfloor$. Thus extensive transit amplification from few stem divisions protects against cancer.

## Depends on

None.

## Proof depends on

- [Thinning of a Poisson process](../../../../Probability/point-processes/poisson-processes/thinning.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Lineage trees, division depths and the Kraft inequality
2. Mutation accumulation along lineages and the leading-order count
3. Optimization over division patterns: balanced trees of logarithmic depth

## Sources

- [S. A. Frank, Y. Iwasa and M. A. Nowak, *Patterns of Cell Division and the Risk of Cancer*, Genetics 163 (2003), 1527-1532](https://doi.org/10.1093/genetics/163.4.1527)

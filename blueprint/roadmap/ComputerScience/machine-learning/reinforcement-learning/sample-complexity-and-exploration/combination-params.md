# Parameter set of a linear combination of base models

For $K, d \in \mathbb{N}$, the
parameter set of the linear combinations of $K$ base models with $d$ features is the set
$\mathcal{W}_0$ of real $K \times d$ matrices with nonnegative entries whose columns sum to $1$,

$$
\mathcal{W}_0 = \Big\{ W \in \mathbb{R}^{K \times d} : W_{ij} \ge 0 \text{ for all } i \in [K]
\text{ and } j \in [d], \text{ and } \sum_{i=1}^{K} W_{ij} = 1 \text{ for all } j \in [d] \Big\},
$$

that is, the matrices whose transpose is row-stochastic: nonnegative entries, each row summing to
$1$.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, *Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*, AISTATS 2020, PMLR 108:2010–2020; arXiv:1910.10597v1, Definition 2.1, which writes the set as $\{W \in [0,1]^{K \times d} : \sum_{i=1}^{K} W_{ij} = 1 \text{ for all } j \in [d]\}$.

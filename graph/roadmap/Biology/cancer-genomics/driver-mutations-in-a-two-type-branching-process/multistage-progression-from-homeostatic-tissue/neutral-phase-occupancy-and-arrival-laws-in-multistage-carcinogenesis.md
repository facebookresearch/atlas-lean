# Occupancy probabilities of the neutral types in multistage carcinogenesis

**Model.** A continuous-time multitype branching process follows a linear pathway $0 \to 1 \to \cdots \to q+1$ from healthy cells (type $0$) to the malignant type $q+1$. A type-$i$ cell divides at rate $b_i$, dies at rate $d_i$ and mutates into type $i+1$ at rate $u_i$ (the mutating cell changes type). The process starts from $N$ healthy cells. Types $0, \dots, k$ are at homeostasis, with $b_i = d_i = 0$, and their mutation rates $u_0, \dots, u_k$ are positive and pairwise distinct.

Without division or death in the homeostatic phase, the lineage of each founder $n$ is a single cell. It stays in type $i \le k$ for a time $W_{n,i}$, exponential with rate $u_i$, and then moves to type $i+1$. Within each lineage the times $W_{n,0}, \dots, W_{n,k}$ are independent, and the lineages of the $N$ founders are independent. The lineage of founder $n$ reaches type $l$ at the arrival time $\tau'_l = W_{n,0} + \cdots + W_{n,l-1}$, with $\tau'_0 = 0$.

**Proposition (occupancy of the neutral types).** For every $0 \le l \le k$ and every time $t \ge 0$, each lineage is in type $l$ at time $t$ with probability

$$p_l(t) = P(\tau'_l \le t < \tau'_{l+1}) = \Big(\prod_{i=0}^{l-1} u_i\Big) \sum_{i=0}^{l} \frac{e^{-u_i t}}{\prod_{j \ne i,\, j \le l} (u_j - u_i)} .$$

For $l = 0$ the empty products equal $1$, and $p_0(t) = e^{-u_0 t}$.

## Remarks

For $1 \le l \le k$ the independent founder indicators give a binomial count of mean $N p_l(t)$ (Zhang and Bozic, Results, "Population Sizes", Equation (2)). The source separately treats small-rate approximations and the first growing type in Appendix A.2.

## Expansion

Being in type $l$ at time $t$ means having made exactly $l$ of the steps. Subtracting $P(\tau'_{l+1} \le t)$ from $P(\tau'_l \le t)$, both given by partial-fraction sums of exponentials, gives $p_l$.

## Sources

- R. Zhang, I. Bozic, "Accumulation of Oncogenic Mutations During Progression from Healthy Tissue to Cancer", Bulletin of Mathematical Biology 86(12) (2024) 142: model (1); Results, "Population Sizes", Equation (2); Appendix A.2, Equations (A5)–(A7) and Lemma 1. <https://doi.org/10.1007/s11538-024-01372-3>, PMCID PMC11522190.

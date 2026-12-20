# List replicability number

Let $X$ be a measurable space and $H\subseteq\{0,1\}^X$. The **list replicability number** $\mathrm{LR}(H)$ is the least nonnegative integer $L$ such that for every $\varepsilon\in(0,+\infty]$ some family of deterministic learning rules is $(\varepsilon,L)$-list replicable for $H$ in the sense of [List replicability of a learning rule](list-replicable-learning-rule.md). The family may depend on $\varepsilon$. Its outputs need not belong to $H$.

If no such $L$ exists, the number is $+\infty$. If no probability distribution on $X\times\{0,1\}$ has infimum error zero over $H$, the list condition is vacuous and $\mathrm{LR}(H)=0$.

## Sources

- `library/CSLibExt/MachineLearning/PACLearning/GlobalStability.lean`, `listReplicabilityNumber`, `IsListReplicable` and the implementation notes: the range including zero and infinity and the vacuous case.
- Z. Chase, S. Moran and A. Yehudayoff, [*Replicability and Stability in Learning*](https://arxiv.org/pdf/2304.03757v2), arXiv:2304.03757v2 (2023), §2.3, the paragraph before Definition 5 and Definition 5, p. 5 (not read; unverified): minimisation over list sizes for a countable domain and labels $\pm1$. [FOCS 2023 edition, *Stability and Replicability in Learning*](https://doi.org/10.1109/FOCS57990.2023.00148) (not read; unverified).

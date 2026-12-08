# Geometric count of mutant nodes in Yule trees

This page concerns the continuous-time version of the binary tree with mutation and reversion. This version is a Yule tree that is observed at a fixed time. The page asks how the number of nodes of nonzero type in the tree at that time is distributed.

**Model.** Every node of a random binary tree carries a type $j \in \{0,1,2,\dots\}$ (the number of accumulated mutations). When a node splits, it has two offspring, and the two offspring of a type-$j$ node have types $0$ (wild type or revertant) and $j+1$ (one more mutation). In continuous time each node splits in this way after an independent $\operatorname{Exp}(\lambda)$ time, with rate $\lambda > 0$ (a Yule tree $\mathcal{T}_t$ observed at time $t \ge 0$). Let $N_t$ be the number of non-root nodes with nonzero type in $\mathcal{T}_t$, and let $m \ge 0$ be an integer.

**Proposition.** *(Continuous time.)* The number $N_t$ of nonzero-type nodes in $\mathcal{T}_t$ is geometric: $\mathbb{P}(N_t = m) = e^{-\lambda t}(1 - e^{-\lambda t})^m$.

## Expansion

The split count of the continuous-time tree at time $t$ is the geometric Yule count.

## Sources

- Q. Huang and N. Privault, "Binary Galton–Watson trees with mutations", *Communications in Nonlinear Science and Numerical Simulation* 156 (2026), 109623, Proposition 3.1, <https://doi.org/10.1016/j.cnsns.2025.109623> (preprint arXiv:2501.10951).

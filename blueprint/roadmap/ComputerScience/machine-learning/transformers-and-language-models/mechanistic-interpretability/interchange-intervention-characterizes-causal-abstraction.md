# Exact interchange-intervention equivalence characterizes constructive causal abstraction

Under input surjectivity onto every high-level variable, a componentwise alignment $\tau$ between low-level model $\mathcal{L}$ and high-level model $\mathcal{H}$ is an exact constructive causal abstraction on input-realizable aligned interventions if and only if all multi-source interchange interventions commute with $\tau$.

Let $\mathcal{L}$ and $\mathcal{H}$ be acyclic deterministic structural causal models with input sets $I_\mathcal{L}, I_\mathcal{H}$ and endogenous sets $V_\mathcal{L}, V_\mathcal{H}$, equipped with a constructive alignment $(\Pi, \tau)$ whose input restriction is $\tau_I : \operatorname{Val}(I_\mathcal{L}) \to \operatorname{Val}(I_\mathcal{H})$. Assume input-realizability: for every $Y \in V_\mathcal{H}$ and every $y \in \operatorname{Val}(Y)$, there exists a low-level input $s \in \operatorname{Val}(I_\mathcal{L})$ such that $\tau_Y(\mathrm{GetVals}(\mathcal{L}, s, \Pi_Y)) = y$.

Then the following are equivalent:

1. $(\Pi, \tau)$ is an exact constructive causal abstraction from $\mathcal{L}$ to $\mathcal{H}$ across all **input-realizable** aligned interventions on subsets of $V_\mathcal{H}$ (that is, interventions setting each block $\Pi_{Y_j}$ to $\mathrm{GetVals}(\mathcal{L}, s_j, \Pi_{Y_j})$ for some source input $s_j \in \operatorname{Val}(I_\mathcal{L})$).

2. For every base input $b \in \operatorname{Val}(I_\mathcal{L})$, every subset of high-level variables $S = \{Y_1, \dots, Y_k\} \subseteq V_\mathcal{H}$ ($k \ge 0$), and every tuple of source inputs $s_1, \dots, s_k \in \operatorname{Val}(I_\mathcal{L})$, the simultaneous multi-source interchange interventions $\mathbf{I}_\mathcal{L} = \{\Pi_{Y_j} \leftarrow \mathrm{GetVals}(\mathcal{L}, s_j, \Pi_{Y_j})\}_{j=1}^{k}$ and $\mathbf{I}_\mathcal{H} = \{Y_j \leftarrow \mathrm{GetVals}(\mathcal{H}, \tau_I(s_j), Y_j)\}_{j=1}^{k}$ commute with $\tau$ on all aligned variables $V_\mathcal{H}$:

$$
\tau\!\left(\mathcal{L}_{\mathbf{I}_\mathcal{L}}(b)\right) = \mathcal{H}_{\mathbf{I}_\mathcal{H}}(\tau_I(b)).
$$

When additionally every low-level block value in $\operatorname{Val}(\Pi_Y)$ is realized by some input $s$, (2) is equivalent to exact constructive abstraction across all aligned interventions. Requiring commutation across all aligned variables $V_\mathcal{H}$ (not merely output variables) is essential for the converse direction.

## Depends on

- [Constructive causal abstraction between structural causal models](constructive-causal-abstraction-between-scms.md)
- [Interchange intervention and distributed subspace alignment](interchange-intervention-and-distributed-alignment.md)

## Proof depends on

- [Constructive causal abstraction between structural causal models](constructive-causal-abstraction-between-scms.md)
- [Interchange intervention and distributed subspace alignment](interchange-intervention-and-distributed-alignment.md)

## Sources

- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, A. Arora, Z. Wu, N. Goodman, C. Potts, and T. Icard, *Causal abstraction: a theoretical foundation for mechanistic interpretability*, Journal of Machine Learning Research 26(83) (2025), 1–64, Section 3.4 (interchange-intervention characterization). <https://jmlr.org/papers/v26/23-0058.html>
- A. Geiger, H. Lu, T. Icard, and C. Potts, *Causal abstractions of neural networks*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 9574–9586, Proposition 1. <https://proceedings.neurips.cc/paper/2021/hash/4f5c422f4d49a5a807eda27434231040-Abstract.html>

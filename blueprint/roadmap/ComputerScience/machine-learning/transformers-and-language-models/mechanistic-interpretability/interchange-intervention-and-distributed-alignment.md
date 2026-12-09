# Interchange intervention and distributed subspace alignment

An interchange intervention replaces a subset of internal variables on a base input with the values they attain on a source input; rotating a neural layer by an orthogonal matrix generalizes this operation to linear subspaces.

Let $\mathcal{M}$ be an acyclic structural causal model with input variables $I$, output variables $O$, and deterministic solution map $\mathrm{GetVals}(\mathcal{M}, b, S)$ returning the value of variable subset $S \subseteq V_\mathcal{M}$ on base input $b \in \operatorname{Val}(I)$.

1. **Interchange intervention.** Given a base input $b \in \operatorname{Val}(I)$, a subset of internal variables $S \subseteq V_\mathcal{M}$, and a source input $s \in \operatorname{Val}(I)$, the **interchange intervention** fixes $S$ to the value it takes under $s$ while evaluating $\mathcal{M}$ on $b$:

$$
\mathcal{M}_{S \leftarrow \mathrm{GetVals}(\mathcal{M}, s, S)}(b).
$$

More generally, for disjoint subsets $S_1, \dots, S_k$ and source inputs $s_1, \dots, s_k$, a **multi-source interchange intervention** simultaneously sets each $S_j \leftarrow \mathrm{GetVals}(\mathcal{M}, s_j, S_j)$.

2. **Distributed interchange intervention (DII).** When a neural layer activation $h \in \mathbb{R}^d$ is transformed by an orthogonal change of basis $R \in O(d)$ with coordinate projection $P_S : \mathbb{R}^d \to \mathbb{R}^{|S|}$, the **distributed interchange intervention** on subspace $S$ replaces $h(b)$ by

$$
\tilde{h}(b, s) = R^\top\!\bigl((I - P_S^\top P_S)\, R h(b) + P_S^\top P_S\, R h(s)\bigr) = h(b) + R^\top P_S^\top P_S R\bigl(h(s) - h(b)\bigr).
$$

## Depends on

- [Constructive causal abstraction between structural causal models](constructive-causal-abstraction-between-scms.md)
- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Proof depends on

- [Constructive causal abstraction between structural causal models](constructive-causal-abstraction-between-scms.md)
- [Feedforward network](../../supervised-learning/backpropagation/net.md)

## Sources

- A. Geiger, H. Lu, T. Icard, and C. Potts, *Causal abstractions of neural networks*, Advances in Neural Information Processing Systems 34 (NeurIPS 2021), 9574–9586, Section 2. <https://proceedings.neurips.cc/paper/2021/hash/4f5c422f4d49a5a807eda27434231040-Abstract.html>
- A. Geiger, D. Ibeling, A. Zur, M. Chaudhary, S. Chauhan, J. Huang, A. Arora, Z. Wu, N. Goodman, C. Potts, and T. Icard, *Causal abstraction: a theoretical foundation for mechanistic interpretability*, Journal of Machine Learning Research 26(83) (2025), 1–64, Definitions 44 and 46. <https://jmlr.org/papers/v26/23-0058.html>

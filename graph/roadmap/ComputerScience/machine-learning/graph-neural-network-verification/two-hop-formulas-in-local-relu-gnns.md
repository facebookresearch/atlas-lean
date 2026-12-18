# Local ReLU GNNs express local two-hop formulas

Let $n\ge 1$. For every local two-hop Presburger formula $\varphi(x)$ over $n$ colors there is an aggregate-combine $n$-GNN $A$ such that, for every finite nonempty directed $n$-graph $G$ and every vertex $v$,

$$
A\text{ accepts }(G,v) \quad\Longleftrightarrow\quad G\models\varphi(v).
$$

The network uses rational coefficients and ReLU at every layer. It may sum over both incoming and outgoing neighbors, but all global readout matrices are zero. Acceptance uses the threshold $1/2$ inclusive on the first final feature.

## Depends on

- [Local modal formulas with two-hop Presburger quantifiers](local-two-hop-presburger-formulas.md)
- [Aggregate-combine graph neural networks](aggregate-combine-graph-neural-networks.md)
- [NGraph](ngraph.md)
- [GNN](gnn.md)
- [Semantics](semantics.md)
- [Computable Activation](computable-activation.md)
- [Std Activation](std-activation.md)
- [Eval](eval.md)
- [Relu](relu.md)

## Proof depends on

None.

## Expansion

Separate the Boolean subformula invariant from the one-hop and two-hop sums. Check the integer threshold test also at one below the threshold, and show that the last layer selects the truth value of the whole formula. The reduction to universal satisfiability also needs an effective translation on finite descriptions.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–5 and 13 (networks and equivalence), and §4.1, Theorem 41 (translation).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), §6.1, Theorem 6.2 and Lemma 6.3, pp. A:29–31 (subformula construction to check).

# Truncated-ReLU GNNs express modal formulas with global Presburger counts

For every $\mathrm{MP}^2$ formula $\varphi(x)$ over $n\ge 1$ colors there is an aggregate-combine $n$-GNN $A$ such that for every finite nonempty directed $n$-graph $G$ and every vertex $v$,

$$
G\models\varphi(v)\quad\Longleftrightarrow\quad A\text{ accepts }(G,v).
$$

The network may use both directions of aggregation and global readout. If the formula is local, the network can be local too. The inputs to the first layer are the color indicators. At each layer $\ell$, write $h(u)$ for the previous feature vector at vertex $u$. The new vector at $v$ is

$$
T\left(C_\ell h(v)
 + A_{\ell,\mathrm{out}}\sum_{(v,u)\in E}h(u)
 + A_{\ell,\mathrm{in}}\sum_{(u,v)\in E}h(u)
 + R_\ell\sum_{u\in V}h(u) + b_\ell\right),
$$

where $V$ and $E$ are the vertices and edges of $G$, and $T(q)=\min(1,\max(0,q))$ acts coordinatewise on rationals. An empty neighbor sum is zero. The global term includes $v$ itself. Locality means that every $R_\ell$ is zero. All four matrices are rational of size $d_\ell\times d_{\ell-1}$ and the bias $b_\ell$ is rational of length $d_\ell$, with positive widths starting at $d_0=n$ and positive depth. Acceptance tests whether the first final coordinate is at least $1/2$. Moreover, some multi-stack machine computes the description of such an $A$ from the code of $\varphi$.

As a coding convention, use the prefix formula code and the network description with activation name $1$ for truncated ReLU, matrices in the order displayed, entries in row order, and reduced fractions with positive denominator.

## Depends on

- [Modal formulas with local and global Presburger counts](modal-presburger-counts.md)
- [Aggregate-combine graph neural networks](aggregate-combine-graph-neural-networks.md)
- [NGraph](ngraph.md)
- [GNN](gnn.md)
- [Semantics](semantics.md)
- [Computable Activation](computable-activation.md)
- [Std Activation](std-activation.md)
- [Eval](eval.md)
- [Truncated Re LU](truncated-re-lu.md)
- [Description](description.md)
- [Matrix Code](matrix-code.md)
- [Rat Code](rat-code.md)
- [Decidability by multi-stack machines](../../../TheoryOfComputation/computability/decidable-and-recognizable-predicates/tm2-decidable.md)

## Proof depends on

None.

## Expansion

Verify the construction on codes and its invariant: after processing a subformula, its coordinate and those of earlier subformulas give their truth values at every vertex. Include the first layer's access to the input colors, the reduction of integer comparisons to threshold tests, the three choices of guard for a count, and the final selection of the whole formula's coordinate.

## Sources

- M. Benedikt, C.-H. Lu, B. Motik and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://doi.org/10.4230/LIPIcs.ICALP.2024.127), ICALP 2024, LIPIcs 297, article 127, §2, Definitions 1–6, Remark 7 and Definitions 9 and 13 (model, guards, comparisons and equivalence), §3.1, Theorem 26 and the construction sketch on p. 127:10 (translation and its effectiveness).
- M. Benedikt, C.-H. Lu and T. Tan, [*Decidability of Graph Neural Networks via Logical Characterizations*](https://arxiv.org/abs/2404.18151v4), arXiv:2404.18151v4 (2025), an unrefereed preprint of the journal version, cited for proof details only and settling nothing on this page: §4.1, Theorem 4.12, Definition 4.13 and Lemma 4.14, pp. A:14–16 (subformula invariant).

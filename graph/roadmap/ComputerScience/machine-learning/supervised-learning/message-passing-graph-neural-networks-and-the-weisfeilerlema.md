# Message-passing graph neural networks and the Weisfeiler–Leman test

A message-passing graph neural network whose initial encoder, neighbor aggregations, node updates and readout are all injective tells apart any two graphs that the one-dimensional Weisfeiler–Leman test tells apart at the same depth.

Let $G$ and $H$ be finite simple graphs, with initial node colors $c_v$ taken from a common set $C$. The **one-dimensional Weisfeiler–Leman test** refines colors by $c^{(0)}_v = c_v$ and

$$
c^{(k+1)}_v = \big(c^{(k)}_v,\ \{\!\{ c^{(k)}_u : u \in N(v) \}\!\}\big),
$$

the pair of a node's old color and the multiset of its neighbors' old colors, with neighbors of equal color counted separately and $v$ itself not among its neighbors. It **distinguishes $G$ and $H$ at round $D$** if the multisets $\{\!\{ c^{(D)}_v \}\!\}$ of round-$D$ colors of the two graphs differ.

A **message-passing graph neural network** consists of an initial encoder $\varphi_0 : C \to F_0$ and, for each layer $k = 0, 1, 2, \dots$, an aggregation $\mathrm{agg}_k$ from multisets of elements of $F_k$ to a set of messages and an update $\mathrm{comb}_k : F_k \times \text{messages} \to F_{k+1}$. On a graph it computes the node features $h^{(0)}_v = \varphi_0(c_v)$ and

$$
h^{(k+1)}_v = \mathrm{comb}_k\big(h^{(k)}_v,\ \mathrm{agg}_k(\{\!\{ h^{(k)}_u : u \in N(v) \}\!\})\big),
$$

and its embedding at depth $D$, for a readout $\rho$ on multisets of elements of $F_D$, is $\rho(\{\!\{ h^{(D)}_v \}\!\})$, taken over all nodes.

**Theorem.** Fix $D$, and let one such network, with readout $\rho$, be applied to both graphs. Suppose that

- $\varphi_0$ is injective,
- $\mathrm{agg}_k$ is injective and $\mathrm{comb}_k$ is injective as a function of the pair for every $k < D$, and
- $\rho$ is injective.

If the Weisfeiler–Leman test distinguishes $G$ and $H$ at round $D$, then the network's depth-$D$ embeddings of $G$ and $H$ differ.

## Remarks

The source's claims beyond the statement above.

- The source states its Theorem 3 with an unspecified depth: "With a sufficient number of GNN layers, $\mathcal A$ maps any graphs $G_1$ and $G_2$ that the Weisfeiler-Lehman test of isomorphism decides as non-isomorphic, to different embeddings if the following conditions hold" (Xu, Hu, Leskovec and Jegelka, Theorem 3).
- In the other direction, with no injectivity assumed, [different embeddings at depth $D$ imply that the Weisfeiler–Leman test distinguishes the graphs at round $D$](../graph-neural-network-verification/wl-distinguishes-at-of-graph-embedding-n.md) (Lemma 2).
- For a countable set $X$ and multisets of bounded size, [some $f : X \to \mathbb R$ makes $(c, M) \mapsto (1+\varepsilon) f(c) + \sum_{x \in M} f(x)$ injective for every irrational $\varepsilon$](../graph-neural-network-verification/exists-gin-sum-universal-bounded-multise.md), and [likewise with values in $\mathbb R^n$](../graph-neural-network-verification/exists-gin-vec-sum-universal-bounded-mul.md) (Lemma 5 and Corollary 6).
- Of other aggregators: "Mean and max-pooling aggregators are still well-defined multiset functions because they are permutation invariant. But, they are not injective" (§5.2).

## Sources

- K. Xu, W. Hu, J. Leskovec and S. Jegelka, *How powerful are graph neural networks?*, ICLR 2019; arXiv:1810.00826, §2 (the Weisfeiler–Leman test), Lemma 2, Theorem 3, Lemma 5, Corollary 6, Lemma 7 and Corollaries 8–9. <https://arxiv.org/pdf/1810.00826>

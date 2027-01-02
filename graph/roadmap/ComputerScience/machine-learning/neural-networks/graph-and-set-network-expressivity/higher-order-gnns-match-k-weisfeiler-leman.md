# Higher-order graph neural networks match the k-dimensional Weisfeiler-Leman test

Graph neural networks that pass messages between k-element vertex sets are never more discriminative than the set-based k-dimensional Weisfeiler–Leman refinement over the same neighbourhoods, and suitable weights with a sign activation make them exactly as discriminative.

**Theorem (higher-order graph neural networks and set-based $k$-WL).** Let $k \ge 2$ and let $(G, \ell)$ be a finite graph with vertex labels. For a $k$-element vertex set $s$, let

$$
N(s) = \bigl\{ t \subseteq V(G) : |t| = k, \ |s \cap t| = k - 1 \bigr\}
$$

be its neighbourhood. (The source splits $N(s)$ into a local part $N_L(s)$, where the two differing vertices are adjacent, and a global part $N_G(s) = N(s) \setminus N_L(s)$; the architecture below sums over their union, so both sides of the theorem use the single multiset over $N(s)$.) The set-based $k$-dimensional Weisfeiler–Leman refinement starts from the colour $c^{(0)}_k(s)$ given by the isomorphism type of the labeled induced subgraph $G[s]$ and sets

$$
c^{(t)}_k(s) = \operatorname{HASH}\Bigl( c^{(t-1)}_k(s), \ \bigl\{\!\!\bigl\{ c^{(t-1)}_k(u) : u \in N(s) \bigr\}\!\!\bigr\} \Bigr)
$$

for an injective $\operatorname{HASH}$. A $k$-GNN computes row vectors

$$
f^{(t)}_k(s) = \sigma\Bigl( f^{(t-1)}_k(s) \, W_1^{(t)} + \sum_{u \in N(s)} f^{(t-1)}_k(u) \, W_2^{(t)} \Bigr),
$$

with $\sigma$ applied entrywise, starting from features $f^{(0)}_k$ consistent with $c^{(0)}_k$ (equal colours give equal features).

1. For every $t \ge 0$, every such initial feature map, every activation $\sigma$ and all weights, $c^{(t)}_k(s) = c^{(t)}_k(s')$ implies $f^{(t)}_k(s) = f^{(t)}_k(s')$.
2. For every $t \ge 0$ there are an initial feature map, a $k$-GNN architecture of this form with the sign activation applied to an affine map (a fixed bias is subtracted before $\sigma$) and weights $W^{(1)}, \dots, W^{(t)}$ such that $f^{(t)}_k(s) = f^{(t)}_k(s')$ if and only if $c^{(t)}_k(s) = c^{(t)}_k(s')$, for all $k$-sets $s, s'$ of $G$.

To compare two graphs, run the refinement and the network on each graph separately, with the same $\operatorname{HASH}$, the same initial feature map and the same weights. The two statements then hold for $k$-sets of either graph, and these $k$-GNNs distinguish the two graphs at round $t$ exactly when this set-based $k$-WL does. The disjoint union of the graphs is not used for this, because it also has $k$-sets that meet both of them. An activation identically equal to a constant, such as $\sigma \equiv 0$, satisfies item 1, but for $t > 0$ it cannot realize item 2 when $c^{(t)}_k$ takes more than one value. A variant with separately weighted sums over $N_L(s)$ and $N_G(s)$ corresponds in the same way to the refinement that hashes the two multisets separately.

## Expansion

The first item is an induction on $t$: equal colours mean equal colours of $s$ and equal multisets of colours over $N(s)$, hence equal features by the induction hypothesis. The second constructs, round by round, weight matrices for which the sign of an affine function of the summed features is injective on the finitely many feature multisets that occur, following the one-dimensional construction, which needs a nonsingular sign matrix. The neighbourhood used by the refinement must be the one summed by the network: for $k = 2$, the sets $\{0, 3\}$ and $\{1, 2\}$ in the graph on $\{0, 1, 2, 3\}$ with edges $01$ and $02$ have the same union neighbourhood multiset but different local neighbourhoods. Pages needed: the set-based $k$-WL refinement, the $k$-GNN layer, the induced-subgraph initialization, and the injective sign-aggregation lemma for finite multisets.

## Depends on

- [Aggregate-combine graph neural networks](../../graph-neural-network-verification/aggregate-combine-graph-neural-networks.md)

## Proof depends on

- [Aggregate-combine graph neural networks](../../graph-neural-network-verification/aggregate-combine-graph-neural-networks.md)

## Sources

- C. Morris, M. Ritzert, M. Fey, W. L. Hamilton, J. E. Lenssen, G. Rattan and M. Grohe, *Weisfeiler and Leman go neural: higher-order graph neural networks*, Proceedings of the AAAI Conference on Artificial Intelligence 33, 4602-4609, 2019, Propositions 3 and 4, with the sign-activation construction of the appendix, with numbering as in arXiv:1810.02244v5. <https://doi.org/10.1609/aaai.v33i01.33014602>

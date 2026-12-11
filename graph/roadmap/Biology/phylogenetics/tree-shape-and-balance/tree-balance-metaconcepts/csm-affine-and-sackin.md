# Affine clade size metaconcepts and the Sackin index

Let $f(x)=mx+a$ with $m,a\in\mathbb{R}$, let $\Phi^{\mathcal{N}}_f$ be the [clade size metaconcept](clade-size-metaconcept.md), and let $S(T)=\sum_{v\ \text{inner}}n_v$ be the Sackin index. For every $T\in\mathcal{T}^\ast_n$ with $k(T)$ inner vertices,

$$\Phi^{\mathcal{N}}_f(T)=m\,S(T)+k(T)\,a .$$

If $m>0$, then on $\mathcal{BT}^\ast_n$, where $k(T)=n-1$, $\Phi^{\mathcal{N}}_f$ ranks trees exactly as $S$ does, and its minimizers on $\mathcal{BT}^\ast_n$ are exactly the minimizers of $S$: the fully balanced tree if $n=2^{h_n}$, and otherwise the trees whose leaves have only the depths $h_n-1$ and $h_n$, where $h_n=\lceil\log_2 n\rceil$. In particular, for $m>0$ and every $n\ge1$, both the [greedy-from-the-bottom tree](clade-size-metaconcept.md) $T^{gfb}_n$ and the maximally balanced tree $T^{mb}_n$ minimize $\Phi^{\mathcal{N}}_f$ on $\mathcal{BT}^\ast_n$.

## Depends on

- [Clade size metaconcept](clade-size-metaconcept.md)

## Proof depends on

- [Minimal and maximal Sackin index for given numbers of leaves and inner vertices](../sackin-and-colless-building-blocks/sackin-index-with-fixed-numbers-of-inner-vertices/extremal-sackin-index-for-given-leaf-and-inner-vertex-counts.md), with $n-1$ inner vertices, for the binary minimizers of $S$ when $n\ge2$.
- [Subtree-size profile of the GFB tree](../greedy-from-the-bottom-trees/subtree-size-profile-of-the-gfb-tree.md), for the lemma that $T^{gfb}_n$ is Fill's complete tree.
- [Minimum Colless index](../tree-balance-indices/minimum-colless-index.md), for the attainment of the minimum Colless index by $T^{mb}_n$.
- [Minimal Colless trees have minimum Sackin index](../tree-balance-indices/minimal-colless-trees-minimize-the-sackin-index.md), for the Sackin minimality of $T^{mb}_n$.

## Expansion

For $n\ge2$, a binary tree has $n-1$ inner vertices. The minimizing construction in the linked Sackin theorem therefore starts with root degree $n-(n-1)+1=2$ and leaf depth $\delta=\lfloor\log_2 n\rfloor$. Its construction then gives $T^{fb}_h$ when $n=2^h$ and, otherwise, exactly the binary trees whose leaves have only the depths $h_n-1$ and $h_n$. For $n=1$ there is a single tree. *The two named minimizers.* For $n=1$ both trees are the one-vertex tree. For $n\ge2$, the linked GFB lemma identifies $T^{gfb}_n$ with Fill's complete tree. That tree is the fully balanced tree with $2^{\lfloor\log_2 n\rfloor}$ leaves in which the first $n-2^{\lfloor\log_2 n\rfloor}<2^{\lfloor\log_2 n\rfloor}$ leaves are replaced by cherries. So $T^{gfb}_n=T^{fb}_h$ when $n=2^h$; otherwise its leaves have exactly the depths $h_n-1$ and $h_n$, and it is a Sackin minimizer. The maximally balanced tree attains the minimum Colless index, and every Colless minimizer minimizes the Sackin index. The source's Remark 2.7 gets both trees from Proposition 2.4, by which both minimize the Colless index, together with the fact that Colless minimizers minimize the Sackin index. It also notes that the greedy-from-the-bottom tree arises by attaching cherries to a fully balanced tree from left to right (p. 12); the complete-tree lemma used above is that construction. Neither tree need be the only minimizer: for $n=6$ they are two distinct minimizers. If $m>0$ and $a=0$, the identity makes $\Phi^{\mathcal{N}}_f$ rank all of $\mathcal{T}^\ast_n$ as $S$ does. With $a\ne0$ the term $k(T)a$ varies on $\mathcal{T}^\ast_n$. For $f(x)=x+2$, the two trees with $8$ leaves of the source's Figure 6 have Sackin indices $23<26$ and $6$ and $4$ inner vertices, and their metaconcept values are $35>34$. For $m>0$ and $a\ge0$, $f$ is strictly increasing and 2-positive, so the [caterpillar is the unique maximizer on arbitrary trees](csm-caterpillar-maximizes.md), and $\Phi^{\mathcal{N}}_f$ is an imbalance index on $\mathcal{T}^\ast_n$ as well as on $\mathcal{BT}^\ast_n$ (Proposition 3.21). The trees minimizing the Colless index are among these minimizers, see [Minimal Colless trees have minimum Sackin index](../tree-balance-indices/minimal-colless-trees-minimize-the-sackin-index.md).

## Sources

- Mareike Fischer, Tom Niklas Hamann, Kristina Wicke, "Metaconcepts of rooted tree balance", *Bulletin of Mathematical Biology* 87(9) (2025), 134, <https://doi.org/10.1007/s11538-025-01509-y> (preprint arXiv:2506.08614), Remark 3.14 with Figure 6 (pp. 30–32) and Proposition 3.21 (pp. 35–36), using Fischer (2021, Theorem 2) as Lemma 2.6, Proposition 2.4 and Remark 2.7 (pp. 9 and 12).

# Limit law of the B2 index of uniform random galled trees

**Setting.** Let $G_n$ be a uniformly random galled tree (a binary phylogenetic network without multiple edges in which every reticulation vertex lies in a vertex-disjoint cycle, or gall; there are finitely many on $n$ leaves, so the uniform law is defined) with $n$ labeled leaves, and let $B_2$ be the entropy balance index of the exit distribution of the directed random walk.

**Theorem.** As $n \to \infty$,

1. $\mathbb{E}[B_2(G_n)] \to 2.707911858984\ldots$;
2. $\operatorname{Var}(B_2(G_n)) \to 0.632774946963\ldots$;
3. $B_2(G_n)$ converges in distribution, and in all moments, to some random variable $B$ with finite moments of all orders.

## Depends on

- [B2 index of a phylogenetic network](b2-index-of-a-phylogenetic-network.md)
- [Grafting property of the B2 index](grafting-property-of-the-b2-index.md)
- [B2 index of a tree as a branching sum](b2-index-of-a-tree-as-a-branching-sum.md)
- [B2 of a galled tree whose root is not in a gall](b2-of-a-galled-tree-whose-root-is-not-in-a-gall.md)

## Expansion

The source also describes the limit and compares networks with trees, which this page does not state: it builds uniform galled trees by replacing each internal vertex of a conditioned critical Galton–Watson tree (offspring law $\eta_0 = \frac{(2-\theta)(\theta^2-3\theta+1)}{2(\theta-1)^2}$, $\eta_1 = 0$, $\eta_2 = \frac32\theta$, $\eta_k = \frac k2\theta^{k-1}$ for $k \ge 3$, with $\theta = (5-\sqrt{17})/4$) by a uniformly chosen gall or cherry gadget, identifies $B$ as the $B_2$ index of the same random blow-up of Kesten's size-biased tree, and shows that such a random blow-up of a fixed tree has $B_2$ dominated by that of the tree in second-order stochastic order.

Two proofs are given. Analytic combinatorics: the grafting property turns the gall decomposition of galled trees into functional equations for the generating function of $\sum_G B_2(G)z^{|G|}/|G|!$, whose square-root singularity at $z = 1/8$ yields the mean and variance limits by singularity analysis. Probabilistic: $B_2$ is continuous for local convergence of networks when the walk's exit height has light tails, and a critical Galton–Watson tree conditioned on size converges locally to Kesten's tree, so $B_2(G_n) \to B_2(G_*)$; moment convergence uses a finite third moment of $\eta$.

## Sources

- François Bienvenu, Jean-Jil Duchamps, Michael Fuchs and Tsan-Cheng Yu, "The $B_2$ index of galled trees", Advances in Applied Probability (2026), 1–44, <https://doi.org/10.1017/apr.2026.10070>; numbering as in arXiv:2407.19454v2: Theorems 2.1, 2.2 and 2.3 (mean, variance and limit law), Theorem 3.8 (local limits), Proposition 3.10 (offspring construction), Theorem 3.11 (galled-tree limit), and Proposition A.25 with Corollaries A.27 and A.28 (tree comparison).

# Fixed-parameter tractability of the rooted SPR distance

Let $X$ be a finite set of taxa and $k$ a nonnegative integer. For rooted binary phylogenetic $X$-trees $T, T'$, the rooted subtree prune and regraft distance equals the maximum agreement forest number, $d_{\mathrm{rSPR}}(T, T') = m(T, T')$ ([Bordewich and Semple 2005, Theorem 2.1](rooted-spragreement-forest/rspr-dist-eq-rooted-maf-number.md)), and its decision problem is [NP-complete](rooted-spragreement-forest/rspr-distance-np-complete.md) (Theorem 1.1 and Corollary 2.2).

Bordewich and Semple (2005, Theorem 3.4) prove that the decision problem parameterized by the distance bound $k$ is fixed-parameter tractable, with an explicit running time: the question $d_{\mathrm{rSPR}}(T, T') \le k$ is decided in time $O((56k)^{2k}p(|X|))$ for a polynomial $p$. Distance $0$ means $T = T'$, where equality is up to isomorphism preserving the root and the leaf labels.

The [linear kernel for maximum agreement forest on multiple trees](linear-kernel-for-maximum-agreement-forest-on-multiple-trees.md) covers two results for pairs of rooted trees: subtree and chain reductions preserve the agreement forest number, and a fully reduced pair at distance $d \ge 1$ has $O(d)$ leaves.

## Depends on

- [Rooted binary phylogenetic tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/rooted-binary-tree.md)
- [Rooted subtree prune and regraft](rooted-spragreement-forest/is-rsprstep.md)
- [Rooted SPR distance](rooted-spragreement-forest/rspr-dist.md)
- [Rooted agreement forest](rooted-spragreement-forest/is-rooted-agreement-forest.md)
- [Maximum agreement forest number for rooted trees](rooted-spragreement-forest/rooted-maf-number.md)
- [rSPR distance equals the maximum agreement forest number](rooted-spragreement-forest/rspr-dist-eq-rooted-maf-number.md)
- [rSPR distance instance](rooted-spragreement-forest/rsprdistance-instance.md)
- [Feasibility of an rSPR distance instance](rooted-spragreement-forest/rsprdistance-feasible.md)
- [The rSPR distance decision problem](rooted-spragreement-forest/rspr-distance-dec.md)
- [rSPR DISTANCE is NP-complete](rooted-spragreement-forest/rspr-distance-np-complete.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

- [Isomorphic trees have the same clusters](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/cluster-set-eq-of-iso.md)
- [Clusters determine an unrooted binary tree](../../../../Combinatorics/elementary-enumeration/counting-binary-phylogenetic-trees/iso-of-cluster-set-eq.md)
- [Linear kernel for maximum agreement forest on multiple trees](linear-kernel-for-maximum-agreement-forest-on-multiple-trees.md)

## Expansion

1. A polynomial-time equality test for rooted binary phylogenetic trees at threshold $k = 0$.
2. The polynomial running time of the subtree and chain reductions and the bound of at most $28k$ leaves after reduction (Lemma 3.3 of the source) when $k \ge 1$ and $d_{\mathrm{rSPR}}(T, T') \le k$.
3. The $O((56k)^{2k}p(|X|))$ time bound for the decision problem on reduced pairs with at most $28k$ leaves.

## Sources

- M. Bordewich and C. Semple, On the computational complexity of the rooted subtree prune and regraft distance, Ann. Comb. 8 (2005), 409–423, Theorems 1.1, 2.1 and 3.4 and Corollary 2.2. <https://doi.org/10.1007/s00026-004-0229-z>

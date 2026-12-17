# The isometry group of BHV tree space is the symmetric group

Let $n \ge 3$ and let $\mathrm{BHV}_n$ be the Billera–Holmes–Vogtmann space of unrooted phylogenetic trees with leaves labeled $1,\dots,n$, parametrized by internal edge lengths. It is made of $(2n-5)!!$ orthants $\mathbb{R}_{\ge 0}^{n-3}$, one per binary topology. Two orthants are glued along the faces where the edges they do not share have length $0$. The space carries the path metric that is Euclidean on each orthant. Equivalently, $\mathrm{BHV}_n$ is the right-angled spherical metric cone over the flag simplicial complex $L_n$, whose vertices are the nontrivial splits of $[n]$ and whose simplices are the sets of pairwise compatible splits.

**Theorem.** Let $n\ge5$. The action of $S_n$ on $\mathrm{BHV}_n$ by permuting leaf labels is faithful, and it is the whole isometry group: $\mathrm{Isom}(\mathrm{BHV}_n)\cong S_n$, and every isometry is induced by a unique permutation of the leaf labels.

In the more common convention, where trees have leaves labeled $0,1,\dots,n$ and tree space has orthants of dimension $n-2$, the statement reads: for $n\ge4$ the isometry group is $S_{n+1}$, acting faithfully by relabeling.

## Remarks

In the source, Theorem 2.1 states that for $n \ge 3$ the isometry group of $\text{BHV}_n$ is isomorphic to $S_n$, its isometries corresponding to permutations of the leaf labels. As printed, it fails for $n = 3$ and $n = 4$: see the Expansion.

## Depends on

- [Tree space](../phylogenetic-tree-space/tree-space.md)
- [BHV distance](../phylogenetic-tree-space/bhv-dist.md)

## Expansion

- Check (derived, not stated in the source) that $\mathrm{BHV}_3$ is a point, with trivial isometry group, and that $\mathrm{BHV}_4$ is a tripod of three rays $\mathbb R_{\ge0}$, one for each split $\{12|34\},\{13|24\},\{14|23\}$, glued at their origins, with isometry group $S_3$, induced by leaf permutations through the surjection $S_4\to S_3$ on the three splits, whose kernel is the Klein four-group, so that the action is not faithful; in the convention with leaves $0,1,\dots,n$ these are the cases $n=2$ and $n=3$.

## Sources

- G. Grindstaff, "The isometry group of phylogenetic tree space is $S_n$", Proceedings of the American Mathematical Society 148 (2020) 4225–4233, <https://doi.org/10.1090/proc/15154>; preprint arXiv:1901.02982. Theorem 2.1 (main theorem; it is printed for a range of $n$ that includes the exceptional cases $n=3,4$, which the statement above excludes), Lemmas 2.2, 2.3, 2.7, 2.8, Proposition 2.5, Corollaries 2.6 and 2.9.

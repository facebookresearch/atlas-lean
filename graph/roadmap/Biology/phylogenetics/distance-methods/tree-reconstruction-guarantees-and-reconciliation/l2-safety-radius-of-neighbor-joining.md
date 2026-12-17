# Euclidean safety radius of neighbor joining for six or more taxa

Eickmeyer, Huggins, Pachter and Yoshida prove that the $\ell_2$ radius of neighbor joining for five taxa is $1/\sqrt3$ and pose computing it for more taxa; it is open what the $\ell_2$ radius is for every $n\ge 6$, that is, the largest relative Euclidean perturbation of a tree metric under which correct reconstruction by neighbor joining holds.

**Setting.** For $n\ge 4$ taxa, a dissimilarity map is a vector $D\in\mathbb{R}^{\binom n2}$ indexed by unordered pairs of taxa. A binary phylogenetic tree $T$ on the taxa with positive edge lengths defines its tree metric $d_T\in\mathbb{R}^{\binom n2}$ (path lengths). A run of neighbor joining on $D$ returns a tree topology; the NJ region of $T$ is the set of $D$ for which neighbor joining returns the topology of $T$, a union of polyhedral NJ cones. Write $\mu(T)$ for the smallest internal edge length of $T$ and $\|\cdot\|_2$ for the Euclidean norm on $\mathbb{R}^{\binom n2}$.

**$\ell_2$ radius.** Following the source, the $\ell_2$ radius of neighbor joining for $n$ taxa is

$$r_2(n)=\inf_T\ \frac{\operatorname{dist}_2\big(d_T,\ \mathbb{R}^{\binom n2}\setminus\mathrm{NJ}(T)\big)}{\mu(T)},$$

the infimum over binary trees $T$ on $n$ taxa with positive edge lengths, where $\mathrm{NJ}(T)$ is the NJ region of $T$. As in the source, which normalizes the pendant edges by shifting the leaves of cherries, only internal edges enter $\mu(T)$.

**Question.** Determine $r_2(n)$ for each $n\ge 6$.

## What would settle it

For each $n\ge 6$ (or for all $n$ by a formula), the exact value of $r_2(n)$, with a proof that every dissimilarity within Euclidean distance $r_2(n)\,\mu(T)$ of $d_T$ yields the topology of $T$ and a family of trees and dissimilarities showing the constant cannot be increased.

## Status

Status (as of 2026-12-12): Open problem as posed by Eickmeyer, Huggins, Pachter and Yoshida (2008, Theorem 4.2 and the sentence after it; Theorem 3.2 in arXiv:0710.5142v1). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source proves "The $l_2$ radius of neighbor-joining for 5 taxa is $1/\sqrt3\approx 0.5773$" and continues: "It is an interesting problem to compute the $l_2$ radius for neighbor-joining with more taxa." It compares the value with [Atteson's theorem](../atteson-s-theorem-on-neighbor-joining/nj-run-splits-of-abs-sub-lt.md), the sup-norm radius $1/2$. Gascuel and Steel study a stochastic analogue of the safety radius, a different quantity.

## Depends on

- [Runs of neighbor joining](../neighbor-joining/njrun.md)
- [Binary phylogenetic tree](../neighbor-joining/is-binary-phylogenetic-tree.md)

## Proof depends on

None.

## Expansion

This node still needs breaking down before it is a single statement task: the source asks to compute an unknown number for each $n\ge 6$, so there is no single proposition until candidate values exist. Planned pages: (1) dissimilarity maps as vectors indexed by unordered pairs, tree metrics of binary phylogenetic trees with positive edge lengths, and the NJ region of a topology; (2) the $\ell_2$ radius $r_2(n)$ as the infimum above, with the source's value $r_2(5)=1/\sqrt3$ as a statement; (3) for each $n\ge 6$ (starting with $n=6$), the value proposition $r_2(n)=c_n$ for an explicit $c_n$, or a general formula valid for all $n$.

## Sources

- K. Eickmeyer, P. Huggins, L. Pachter, R. Yoshida, "On the optimality of the neighbor-joining algorithm", *Algorithms for Molecular Biology* 3 (2008), 5. <https://doi.org/10.1186/1748-7188-3-5>; Theorem 3.2 and the following sentence in arXiv:0710.5142v1. <https://arxiv.org/abs/0710.5142v1>
- K. Atteson, "The performance of neighbor-joining methods of phylogenetic reconstruction", *Algorithmica* 25(2–3) (1999), 251–278. <https://doi.org/10.1007/PL00008277>
- O. Gascuel, M. Steel, "A 'stochastic safety radius' for distance-based tree reconstruction", *Algorithmica* 74(4) (2016), 1386–1403. <https://doi.org/10.1007/s00453-015-0005-y>

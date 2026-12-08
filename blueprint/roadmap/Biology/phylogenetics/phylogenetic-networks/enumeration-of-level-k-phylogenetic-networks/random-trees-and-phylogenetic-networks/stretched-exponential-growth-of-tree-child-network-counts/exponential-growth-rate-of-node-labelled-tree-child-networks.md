# Exponential growth rate of node-labelled tree-child networks

**Setting.** A tree-child network is a rooted binary phylogenetic network (root of out-degree $1$, tree nodes of in-/out-degree $1/2$, reticulation nodes of in-/out-degree $2/1$, leaves of in-degree $1$) in which every non-leaf node has at least one child that is not a reticulation node. Let $\mathrm{TC}_{n,k}$ be the number of tree-child networks with $n$ labelled leaves and $k$ reticulation nodes, and let $\widehat{\mathrm{TC}}_N$ be the number of tree-child networks with $N$ non-root nodes that are all bijectively labelled. Such networks exist only for odd $N$, since $n+k=(N+1)/2$.

**Reduction to leaf-labelled counts.** For odd $N$,

$$
\widehat{\mathrm{TC}}_N=\sum_{n=\lceil (N+3)/4\rceil}^{(N+1)/2}\frac{N!}{n!}\,\mathrm{TC}_{n,(N+1)/2-n}.
$$

**Theorem.** As $N\to\infty$ through odd integers,

$$
\widehat{\mathrm{TC}}_N=\left(\frac{3}{e^5}+o(1)\right)^{N/4}N^{5N/4}.
$$

More precisely, with $a_1\approx-2.3381$ the largest zero of the Airy function $\mathrm{Ai}$,

$$
\widehat{\mathrm{TC}}_N=\Omega\!\left(N^{1/12}e^{a_1(3N/4)^{1/3}}\left(\frac{3}{e^5}\right)^{N/4}N^{5N/4}\right),\qquad \widehat{\mathrm{TC}}_N=O\!\left(N^{2}e^{\sqrt{3N}/2}\left(\frac{3}{e^5}\right)^{N/4}N^{5N/4}\right).
$$

So $(3/e^5)^{1/4}$ is the base of the exponential growth beyond the dominant factor $N^{5N/4}$; the bounds still differ by a stretched-exponential factor.

## Remarks

**The source's claims beyond the statement above.** Fuchs, Yu and Zhang prove the reduction formula "with the following two results from [8]", the first of them "(i) The number $n$ of leaves, the number $k$ of reticulation nodes, and the number $N$ of non-root nodes satisfy: $n + k = \frac{N + 1}{2}$; see equation (5) in [8]." They count fully labelled networks as follows: "in order to generate all tree-child networks with $N$ labeled non-root nodes, we can take a tree-child network with $n$ labeled leaves and $N$ non-root nodes, choose $n$ of the $N$ labels and use them to relabel the leaves such that the order between labels is preserved, and finally distribute the remaining $N - n$ labels arbitrarily to the non-leaf and non-root nodes." (proof of Lemma 6). Reference [8] is McDiarmid, Semple and Welsh.

McDiarmid, Semple and Welsh write: "For each vertex $v$, let $D(v)$ denote the set of strict descendants of $v$, that is, the set of vertices other than $v$ that can be reached by a directed path from $v$." and "Lemma 5.1. In a tree-child network, let $v$ and $v'$ be distinct vertices. Then $D(v) \neq D(v')$." From it they conclude: "Thus a tree-child network has no non-trivial automorphism which fixes each leaf." (Section 5).

## Sources

- Michael Fuchs, Guan-Ru Yu, Louxin Zhang, "On the asymptotic growth of the number of tree-child networks", European Journal of Combinatorics 93 (2021), 103278, <https://doi.org/10.1016/j.ejc.2020.103278>. Published version of arXiv:2003.08049, cited next; locators and quotations are those of arXiv:2003.08049v2.
- Michael Fuchs, Guan-Ru Yu and Louxin Zhang, "On the Asymptotic Growth of the Number of Tree-Child Networks", arXiv:2003.08049v2 (2020): Corollary 1 (exponential growth rate), Lemma 6 (reduction formula), Proposition 6 (lower bound), Proposition 7 (upper bound), with Lemma 2, Proposition 2 (bijection with words) and Lemma 5 (crude bound on the word counts). <https://arxiv.org/abs/2003.08049v2>
- C. McDiarmid, C. Semple and D. Welsh, "Counting phylogenetic networks", Annals of Combinatorics 19 (2015), no. 1, 205–224, <https://doi.org/10.1007/s00026-015-0260-2>: Section 5 and Lemma 5.1. Locators and quotations are those of the authors' copy, <https://www.math.canterbury.ac.nz/~c.semple/papers/MSW13.pdf>.

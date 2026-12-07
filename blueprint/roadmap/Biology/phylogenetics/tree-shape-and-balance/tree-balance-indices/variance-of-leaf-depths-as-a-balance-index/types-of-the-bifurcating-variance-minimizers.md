# Types of the bifurcating variance minimizers

This page asks what the multiset of leaf depths can look like in a bifurcating tree with $n$ leaves that has the smallest variance of the leaves' depths among all bifurcating trees with $n$ leaves.

**Definitions.** Rooted trees here have no out-degree-1 nodes. A tree is **bifurcating** when every internal node has exactly two children. For a rooted tree $T$ with leaf set $L(T)$, $|L(T)| = n$, let $\delta_T(x)$ be the depth of leaf $x$ (number of edges from the root), and let $\delta(T)$ be the depth of $T$, the largest depth of a leaf. Let $S(T) = \sum_x\delta_T(x)$ be the Sackin index and $S^{(2)}(T) = \sum_x\delta_T(x)^2$. The **variance of the leaves' depths** is

$$V(T) = \frac1n S^{(2)}(T) - \frac{1}{n^2}S(T)^2.$$

Take an integer $j \ge 0$ and positive integers $l_1 < \dots < l_j$. A bifurcating tree $T$ with $n$ leaves and depth $\delta = \delta(T)$ is **of type $T_{n;l_1,\dots,l_j}$** when its leaves have only the maximal depth $\delta$ and the submaximal depth $\delta - 1$, plus a single leaf of each depth $\delta - l_i$, for $i = 1,\dots,j$. For $j = 0$ the type is written $T_{n;-}$.

**Theorem.** Minimizers belong to explicit families of trees: for $n \ge 5$, if a bifurcating tree $T$ with $n$ leaves has the minimum value of $V$ among all bifurcating trees with $n$ leaves, then $T$ is of some type $T_{n;l_1,\dots,l_j}$ with $5 \le l_1 < \dots < l_j \le \delta(T) - 2$.

## Sources

- T. M. Coronado, A. Mir, F. Rosselló, L. Rotger, "On Sackin's original proposal: the variance of the leaves' depths as a phylogenetic balance index", BMC Bioinformatics 21 (2020) 154, Theorem 2 (Results), with Definition 3 (Methods), <https://doi.org/10.1186/s12859-020-3405-1>, PMCID PMC7181513.

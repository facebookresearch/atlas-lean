# Caterpillar maximizes the symmetry nodes index

This page asks for the largest value that the symmetry nodes index can take on rooted binary trees with a fixed number of leaves. It also asks which trees attain that value.

Let $T$ be a rooted binary tree with $n$ leaves. An interior node is a **symmetry node** if its two maximal pendant subtrees are isomorphic (same shape). With $s(T)$ the number of symmetry nodes, the **symmetry nodes index** is

$$\mathrm{SNI}(T)=(n-1)-s(T),$$

the number of interior nodes that are not symmetry nodes. Small values mean balanced trees. $\max_T$ is taken over all rooted binary trees $T$ with $n$ leaves. Two leaves form a **cherry** if they have the same parent. For $n\ge2$, the **caterpillar** with $n$ leaves is the unique rooted binary tree with $n$ leaves that contains only one cherry.

**Theorem.** For $n\ge2$, $\max_T\mathrm{SNI}(T)=n-2$, attained uniquely by the caterpillar.

## Sources

- S. J. Kersting, M. Fischer, "Measuring tree balance using symmetry nodes -- a new balance index and its extremal properties", arXiv:2105.00719 (2021), Theorem 3.3, <https://doi.org/10.48550/arXiv.2105.00719>.

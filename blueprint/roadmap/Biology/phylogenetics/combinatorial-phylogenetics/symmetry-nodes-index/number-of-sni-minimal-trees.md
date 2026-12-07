# Number of SNI-minimal trees

This page counts the rooted binary tree shapes with a fixed number of leaves that attain the smallest possible value of the symmetry nodes index.

Let $T$ be a rooted binary tree with $n$ leaves. An interior node is a **symmetry node** if its two maximal pendant subtrees are isomorphic (same shape). With $s(T)$ the number of symmetry nodes, the **symmetry nodes index** is

$$\mathrm{SNI}(T)=(n-1)-s(T),$$

the number of interior nodes that are not symmetry nodes. A tree with $n$ leaves is **$\mathrm{SNI}$-minimal** if its index equals the minimum of $\mathrm{SNI}$ over all rooted binary trees with $n$ leaves. Trees are counted up to isomorphism (as shapes).

Let $wt(n)$ be the binary weight of $n$ (number of ones in its binary expansion). For an integer $k\ge2$, the double factorial $(2k-3)!!$ is the product $1\cdot3\cdot5\cdots(2k-3)$ of the odd numbers up to $2k-3$. A **rooted binary weight tree** for $n=\sum_i n_i2^i$ is any tree obtained from an arbitrary rooted binary "top tree" with $wt(n)$ leaves by replacing its leaves with fully balanced trees of heights $i$, one for each $i$ with $n_i=1$. The fully balanced tree of height $i$ is the unique rooted binary tree with $2^i$ leaves all of whose interior nodes are symmetry nodes.

**Theorem.** The number of $\mathrm{SNI}$-minimal trees with $n$ leaves is $(2\,wt(n)-3)!!$ (equal to $1$ when $wt(n)=1$).

## Expansion

The count $(2k-3)!!$ is the number of rooted binary top trees on $k=wt(n)$ distinguishable blocks.

## Sources

- S. J. Kersting, M. Fischer, "Measuring tree balance using symmetry nodes -- a new balance index and its extremal properties", arXiv:2105.00719 (2021), Theorem 3.9, <https://doi.org/10.48550/arXiv.2105.00719>.

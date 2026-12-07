# Weight trees minimize the symmetry nodes index

This page asks for the smallest value that the symmetry nodes index can take on rooted binary trees with a fixed number of leaves. It also asks which trees, the most balanced ones under this index, attain that value.

Let $T$ be a rooted binary tree with $n$ leaves. An interior node is a **symmetry node** if its two maximal pendant subtrees are isomorphic (same shape). With $s(T)$ the number of symmetry nodes, the **symmetry nodes index** is

$$\mathrm{SNI}(T)=(n-1)-s(T),$$

the number of interior nodes that are not symmetry nodes. Small values mean balanced trees. $\min_T$ is taken over all rooted binary trees $T$ with $n$ leaves. The index satisfies $\mathrm{SNI}((T_a,T_b))=\mathrm{SNI}(T_a)+\mathrm{SNI}(T_b)+\delta$, where $(T_a,T_b)$ is the tree whose root has maximal pendant subtrees $T_a$ and $T_b$. Here $\delta=0$ if the root is a symmetry node and $\delta=1$ otherwise.

Let $wt(n)$ be the binary weight of $n$ (number of ones in its binary expansion). Write $n=\sum_i n_i2^i$ with each $n_i\in\{0,1\}$. The **fully balanced tree** of height $i$ is the unique rooted binary tree with $2^i$ leaves all of whose interior nodes are symmetry nodes. For $i=0$ it is the single leaf. A **rooted binary weight tree** for $n=\sum_i n_i2^i$ is any tree obtained from an arbitrary rooted binary "top tree" with $wt(n)$ leaves by replacing its leaves with fully balanced trees of heights $i$, one for each $i$ with $n_i=1$.

**Theorem.** $\min_T\mathrm{SNI}(T)=wt(n)-1$, attained exactly by the rooted binary weight trees. In particular the fully balanced tree is the unique minimizer, with $\mathrm{SNI}=0$, exactly when $n$ is a power of two.

## Expansion

The root of a tree is a symmetry node only if both pendant subtrees have the same number of leaves and the same shape; inductively, a tree with $\mathrm{SNI}=0$ must be fully balanced, so $n$ is a power of two. For general $n$, induction on $n$ using the recursion for $\mathrm{SNI}$ and the subadditivity $wt(a+b)\le wt(a)+wt(b)$ yields $\mathrm{SNI}\ge wt(n)-1$, with equality exactly when every non-symmetry node lies in a top tree over fully balanced blocks.

## Sources

- S. J. Kersting, M. Fischer, "Measuring tree balance using symmetry nodes -- a new balance index and its extremal properties", arXiv:2105.00719 (2021), Theorem 3.5, <https://doi.org/10.48550/arXiv.2105.00719>.

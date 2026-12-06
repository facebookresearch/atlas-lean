# Lower bound for expected MAST under relabelling

Let $T_1$ be any rooted binary tree with $n\ge2$ leaves and let $T_2$ be obtained from $T_1$ by a uniformly random relabelling of its leaves. Then $\mathbb{E}\bigl[\mathrm{mast}(T_1,T_2)\bigr]\;\ge\;\bigl(1-e^{-1}\bigr)\frac{n}{4\lceil\sqrt n\,\rceil}\;\ge\;\frac{1-e^{-1}}{8}\sqrt n$.

For rooted binary leaf-labelled trees $T_1,T_2$ on the same $n$ leaves, $\mathrm{mast}(T_1,T_2)$ is the largest $|Y|$ such that the restrictions $T_1|_Y$ and $T_2|_Y$ are isomorphic as leaf-labelled trees.

**Theorem.** Let $T_1$ be any rooted binary tree with $n\ge2$ leaves and let $T_2$ be obtained from $T_1$ by a uniformly random relabelling of its leaves (equivalently, $T_1,T_2$ are independent and uniform among labelled trees with the same tree shape). Then, with $k=\lceil\sqrt n\,\rceil$,

$$
\mathbb{E}\bigl[\mathrm{mast}(T_1,T_2)\bigr]\;\ge\;\bigl(1-e^{-1}\bigr)\frac{n}{4\lceil\sqrt n\,\rceil}\;\ge\;\frac{1-e^{-1}}{8}\sqrt n ,
$$

where the first bound equals $\frac{1-e^{-1}}{4}\sqrt n$ when $n$ is a perfect square.

The $\sqrt n$ lower bound holds for *every* shape, including caterpillars and balanced trees; the shape only changes constants.

## Expansion

Lower bound: blob sizes are integers, so the blobification is taken with the integer $k=\lceil\sqrt n\,\rceil$, which satisfies $2\le k\le n$ for $n\ge2$ and $k^2\ge n$. It has $s\ge n/(4k)$ blobs. Choosing one leaf from each blob gives an unlabelled *scaffold tree* that is the same for $T_1$ and its relabelling. The blob of $T_2$ at the same scaffold position is a uniformly random set of the same size, at least $k$, so it meets the blob of $T_1$ with probability at least $1-(1-k/n)^k\ge1-e^{-k^2/n}\ge1-e^{-1}$. One common leaf from each meeting pair spans a common agreement subtree, so its expected size is at least $(1-e^{-1})s\ge(1-e^{-1})n/(4\lceil\sqrt n\,\rceil)$, and $\lceil\sqrt n\,\rceil\le2\sqrt n$ gives the second bound. The choice $k\approx\sqrt n$ balances the number of blobs ($\approx n/k$) against the meeting probability (bounded below once $k^2\ge n$).

## Sources

- P. Misra, S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for a given tree shape*, SIAM Journal on Discrete Mathematics 33 (2019) 2316–2325, <https://doi.org/10.1137/18M1213695>; preprint arXiv:1809.04488 (Theorem 2.6). Theorem 2.6 is printed with the constant $\frac{1-e^{-1}}4\sqrt n$ and a $\sqrt n$-blobification; the bound above makes the integer choice of $k$ explicit.

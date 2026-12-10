# Expected MAST of a relabelled tree has order √n

This page asks for the order of growth of the expected size of a maximum agreement subtree of a rooted binary tree and a uniformly random relabelling of its leaves, for an arbitrary tree shape.

For rooted binary leaf-labelled trees $T_1,T_2$ on the same $n$ leaves, $\mathrm{mast}(T_1,T_2)$ is the largest $|Y|$ such that the restrictions $T_1|_Y$ and $T_2|_Y$ are isomorphic as leaf-labelled trees.

**Theorem.** Let $T_1$ be any rooted binary tree with $n$ leaves and let $T_2$ be obtained from $T_1$ by a uniformly random relabelling of its leaves (equivalently, $T_1,T_2$ are independent and uniform among labelled trees with the same tree shape). Then $\mathbb{E}[\mathrm{mast}(T_1,T_2)]=\Theta(\sqrt n)$ for every tree shape.

## Sources

- P. Misra, S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for a given tree shape*, SIAM Journal on Discrete Mathematics 33 (2019) 2316–2325, <https://doi.org/10.1137/18M1213695>; preprint arXiv:1809.04488 (Theorem 3.9).

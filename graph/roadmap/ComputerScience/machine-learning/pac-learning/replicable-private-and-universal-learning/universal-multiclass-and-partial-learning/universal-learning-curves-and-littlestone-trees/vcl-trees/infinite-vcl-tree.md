# Infinite VCL trees

A class $H \subseteq \{0,1\}^X$ has an **infinite VCL tree** if there is a tree for $H$
of depth $\infty$ as in [VCL trees](vcl-tree.md). A node at level $k$ carries $k+1$
points of $X$. Each finite path from the root must be realized by a member of $H$,
which may depend on the path. No single member need realize an entire infinite branch.

## Sources

- O. Bousquet, S. Hanneke, S. Moran, R. van Handel and A. Yehudayoff, *A Theory of Universal Learning*, [arXiv:2011.04483v1](https://arxiv.org/pdf/2011.04483v1) (2020), Definition 1.8, p. 6. STOC 2021 edition (not read; unverified).
- O. Bousquet, S. Hanneke, S. Moran, J. Shafer and I. Tolstikhin, *Fine-Grained Distribution-Dependent Learning Curves*, [COLT 2023](https://proceedings.mlr.press/v195/bousquet23a/bousquet23a.pdf), Definitions 22 and 23, pp. 15–16; [arXiv:2208.14615v2](https://arxiv.org/pdf/2208.14615v2), Definitions 2.12 and 2.13, p. 11. The authors call these trees infinite strong VCL trees, credit the construction to Bousquet, Hanneke, Moran, van Handel and Yehudayoff, and test only paths of positive length.

# k-blobifications with at least n/(4k) blobs

For every integer $k$ with $2\le k\le n$, every rooted binary leaf-labelled tree with $n$ leaves has a $k$-blobification with at least $n/(4k)$ blobs.

A *cherry blob* of a rooted binary tree is the set of leaves below a vertex (a clade), an *edge blob* is a nonempty difference $C_1\setminus C_2$ of two clades, and, for an integer $k$, a $k$-*blobification* is a family of pairwise disjoint blobs each of size between $k$ and $2k-2$.

The range matters: for $k=1$ no blob has size between $1$ and $0$, and for $k>n$ no blob has $k$ leaves, while $n/(4k)>0$ in both cases.

## Sources

- P. Misra, S. Sullivant, *Bounds on the expected size of the maximum agreement subtree for a given tree shape*, SIAM Journal on Discrete Mathematics 33 (2019) 2316–2325, <https://doi.org/10.1137/18M1213695>; preprint arXiv:1809.04488 (Proposition 2.4).

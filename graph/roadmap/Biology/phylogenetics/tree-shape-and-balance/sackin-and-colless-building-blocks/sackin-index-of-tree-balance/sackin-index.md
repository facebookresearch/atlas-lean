# Sackin index of a rooted tree

A *rooted tree* here is a finite tree with a designated root in which every vertex that is not a leaf has at least two children. Rooted trees are taken up to isomorphism of rooted trees, so their leaves carry no labels and the children of a vertex are not ordered. The vertices without children are the *leaves*, the others are the *inner vertices*, and the *depth* $\delta_x$ of a leaf $x$ is the number of edges on the path from the root to $x$.

The **Sackin index** of a rooted tree $T$ is the sum of the depths of its leaves,

$$
\mathcal S(T)=\sum_{x\text{ a leaf of }T}\delta_x .
$$

## Remarks

The source's claims beyond the statement above. Fischer, Section 2: trees are taken to be *binary* unless said otherwise explicitly, meaning that a tree with any internal node has a root node $\rho$ of degree 2 and every other internal node of degree 3; the one rooted binary tree with no internal node is the tree with a single node and no edge, whose only node is, as a technicality, defined to be at once its root and its sole leaf, which makes it the one case in which the root is not internal.

## Expansion

Each leaf $x$ lies below exactly $\delta_x$ inner vertices, its proper ancestors, so $\mathcal S(T)$ is also the sum, over the inner vertices $u$, of the number $n_u$ of leaves below $u$. If $T$ has $n\ge2$ leaves and $T_1,\ldots,T_r$ are the subtrees rooted at the children of the root, with $n_1,\ldots,n_r$ leaves, then $\mathcal S(T)=\sum_i\bigl(\mathcal S(T_i)+n_i\bigr)=\sum_i\mathcal S(T_i)+n$. The one-vertex tree has $\mathcal S=0$.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2, pp. 518–519 (rooted trees with no vertex of degree two other than the root, binary trees, the one-vertex tree, leaf depth), and Definition 2 (p. 520). Definition 1 (p. 520) and Lemma 1 (p. 521) give the subtree-size form for binary trees. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).

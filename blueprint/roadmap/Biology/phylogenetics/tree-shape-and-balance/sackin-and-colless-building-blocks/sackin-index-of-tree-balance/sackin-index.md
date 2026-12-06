# Sackin index of a rooted tree

A *rooted tree* here is a finite tree with a designated root in which every vertex that is not a leaf has at least two children. Rooted trees are taken up to isomorphism of rooted trees, so their leaves carry no labels and the children of a vertex are not ordered. The vertices without children are the *leaves*, the others are the *inner vertices*, and the *depth* $\delta_x$ of a leaf $x$ is the number of edges on the path from the root to $x$. The rooted tree with one leaf is a single vertex, which is both its root and its leaf; in a rooted tree with $n\ge2$ leaves the root is an inner vertex. A rooted tree is *binary* if every inner vertex has exactly two children.

The **Sackin index** of a rooted tree $T$ is the sum of the depths of its leaves,

$$
\mathcal S(T)=\sum_{x\text{ a leaf of }T}\delta_x .
$$

## Depends on

None.

## Proof depends on

None.

## Expansion

Each leaf $x$ lies below exactly $\delta_x$ inner vertices, its proper ancestors, so $\mathcal S(T)$ is also the sum, over the inner vertices $u$, of the number $n_u$ of leaves below $u$. If $T$ has $n\ge2$ leaves and $T_1,\ldots,T_r$ are the subtrees rooted at the children of the root, with $n_1,\ldots,n_r$ leaves, then $\mathcal S(T)=\sum_i\bigl(\mathcal S(T_i)+n_i\bigr)=\sum_i\mathcal S(T_i)+n$. The one-vertex tree has $\mathcal S=0$.

## Sources

- M. Fischer, [“Extremal values of the Sackin tree balance index”](https://doi.org/10.1007/s00026-021-00539-2), *Annals of Combinatorics* 25 (2021), 515–541: Section 2, pp. 518–519 (rooted trees with no vertex of degree two other than the root, binary trees, the one-vertex tree, leaf depth), and Definition 2 (p. 520). Definition 1 (p. 520) and Lemma 1 (p. 521) give the subtree-size form for binary trees. The statements and their numbering are the same in [arXiv:1801.10418v6](https://arxiv.org/abs/1801.10418v6).

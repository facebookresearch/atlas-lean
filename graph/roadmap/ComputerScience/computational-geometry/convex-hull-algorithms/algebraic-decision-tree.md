# Algebraic decision tree

Fix positive integers $N$ and $d$. An **algebraic decision tree** on $N$ real coordinates and of order $d$ is defined inductively by:

- a leaf labelled by a Boolean answer; or
- a branch labelled by a multivariate polynomial $f\in\mathbb R[z_1,\ldots,z_N]$ whose total degree is at most $d$, together with three algebraic decision subtrees of the same dimension and order, in negative, zero, and positive order.

## Remarks

The source's claims beyond the statement above. Mount's Lecture 3 states:

> For example, we could express the orientation test involving points $p_1=(z_1,z_2)$, $p_2=(z_3,z_4)$, and $p_3=(z_5,z_6)$ as an algebraic function of degree two as follows:
>
> $$
> \det\begin{pmatrix}1&z_1&z_2\\1&z_3&z_4\\1&z_5&z_6\end{pmatrix}
> =(z_3z_6-z_5z_4)-(z_1z_6-z_5z_2)+(z_1z_4-z_3z_2).
> $$

The formal operational claims are stated by other declaration pages as follows.

- [A leaf returns its Boolean label after no tests](run-leaf.md).
- [A branch evaluates its polynomial, follows the negative, zero, or positive child, and charges one test](run-branch.md).
- [A leaf has height zero](height-leaf.md).
- [A branch's height is one plus the maximum height of its three children](height-branch.md).
- [A tree decides a set exactly when its returned Boolean agrees pointwise with membership](decides-iff.md).
- [Every input uses at most the tree's height in tests](run-steps-le-height.md).

## Sources

- D. G. Kirkpatrick and R. Seidel, "The ultimate planar convex hull algorithm?", *SIAM Journal on Computing* 15(1) (1986), 287–299, <https://doi.org/10.1137/0215021>: Section 5, the definition of a $d$-th order algebraic decision tree, read in a [posted scan](https://www.ibr.cs.tu-bs.de/courses/ws2324/ag/papers/Ch2/KirkSeidel.pdf).
- D. M. Mount, *CMSC 754: Computational Geometry*, lecture notes, University of Maryland, Spring 2020, <https://www.cs.umd.edu/class/spring2020/cmsc754/Lects/cmsc754-spring2020-lects.pdf>: Lecture 3, "Lower Bound (Optional)", p. 20.

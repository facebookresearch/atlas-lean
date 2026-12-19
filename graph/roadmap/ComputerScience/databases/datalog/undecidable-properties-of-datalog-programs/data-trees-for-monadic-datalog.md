# Data trees for monadic Datalog

A database is a finite rooted tree in which each node carries exactly one letter from an infinite alphabet $\Sigma$. Write $x\downarrow y$ when $y$ is a child of $x$. Its transitive closure $x\downarrow_+y$ is **proper** descent: the path from $x$ to $y$ must contain at least one edge. The binary predicate $x\sim y$ tests equality of the two labels, not equality of the nodes. For each $a\in\Sigma$, the unary predicate $a(x)$ tests whether $x$ has label $a$.

The paper considers unranked trees, ranked trees of fixed rank (bounded branching), and words. On a word the two axes are, respectively, the next position and a strictly later position.

## Depends on

- [Rooted tree in a digraph](../../../../GraphTheory/directed-graphs/directed-acyclic-graphs-and-topological-orders/is-rooted-tree.md)

## Proof depends on

None (definition).

## Expansion

Separate the class of input trees from its relational signature so that the same label tests and axes can be interpreted on each of the three classes.

## Sources

- Filip Mazowiecki, Joanna Ochremiak and Adam Witkowski, [*Eliminating Recursion from Monadic Datalog Programs on Trees*](https://doi.org/10.1007/978-3-662-48057-1_31), MFCS 2015, pp. 394–406. [Extended version, arXiv:1505.02444v1](https://arxiv.org/abs/1505.02444v1), §2 (tree signature), §4 (word axes), Appendix C.1 (proper descent) and Appendix C.2 (fixed rank).

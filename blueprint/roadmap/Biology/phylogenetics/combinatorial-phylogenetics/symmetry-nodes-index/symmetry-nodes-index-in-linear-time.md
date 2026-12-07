# Symmetry nodes index in linear time

This page is about the computational cost of the symmetry nodes index. It asks how fast, and with how much memory, the index of a given rooted binary tree can be evaluated.

Let $T$ be a rooted binary tree with $n$ leaves. An interior node is a **symmetry node** if its two maximal pendant subtrees are isomorphic (same shape). With $s(T)$ the number of symmetry nodes, the **symmetry nodes index** is

$$\mathrm{SNI}(T)=(n-1)-s(T),$$

the number of interior nodes that are not symmetry nodes. Here $O(n)$ denotes a quantity bounded by a constant multiple of $n$.

**Theorem.** $\mathrm{SNI}(T)$ can be computed in $O(n)$ time and $O(n)$ space.

## Expansion

Linear time follows from a Colbourn–Booth-style bottom-up labelling that assigns equal labels exactly to isomorphic subtrees at the same depth, so a node is a symmetry node iff its two children have equal labels.

## Sources

- S. J. Kersting, M. Fischer, "Measuring tree balance using symmetry nodes -- a new balance index and its extremal properties", arXiv:2105.00719 (2021), Theorem 3.1, <https://doi.org/10.48550/arXiv.2105.00719>.

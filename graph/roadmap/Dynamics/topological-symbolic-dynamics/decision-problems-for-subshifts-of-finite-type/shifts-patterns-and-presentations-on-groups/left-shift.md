# Left shift of configurations on a group

Let $G$ be a [group](../../../../GroupTheory/group-basics/group.md) and $A$ a set of colours. A *configuration* is a map $x\colon G\to A$. For $g\in G$, the *left shift* by $g$ takes $x$ to the configuration $gx$ with

$$
(gx)(h)=x(g^{-1}h)\quad\text{for every }h\in G.
$$

The inverse makes these shifts a left action: [the shift by a product is the composite of the shifts](../left-shift-mul.md), $(gh)x=g(hx)$, and [the shift by the identity](../left-shift-one.md) fixes $x$. When $A$ is a topological space, each of them is [continuous](../continuous-left-shift.md) for the product topology on $A^G$.

## Sources

- N. Carrasco-Vargas, "On a Rice theorem for dynamical properties of SFTs on groups", Archiv der Mathematik 124 (2025), no. 6, 591–603, https://doi.org/10.1007/s00013-025-02125-x; Section 2 of arXiv:2401.10347v3.

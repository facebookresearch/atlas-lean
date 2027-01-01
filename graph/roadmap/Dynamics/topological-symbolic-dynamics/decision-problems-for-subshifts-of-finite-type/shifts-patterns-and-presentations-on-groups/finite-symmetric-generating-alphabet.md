# Finite symmetric generating alphabet of a group

A *finite symmetric generating alphabet* of a [group](../../../../GroupTheory/group-basics/group.md) $G$ is a finite set $S$ of letters with a map $s\mapsto\bar s$ from $S$ to $G$ such that

- the values $\bar s$, for $s\in S$, [generate](../../../../GroupTheory/group-basics/generated-subgroup.md) $G$;
- the inverse of every value is a value: for every $s\in S$ there is a $t\in S$ with $\bar t=\bar s^{-1}$.

Different letters may have the same value. A finite set $S\subseteq G$ that generates $G$ and is closed under inverses is an example, each element being its own value.

## Sources

- introduced here, for the finite symmetric generating sets of N. Carrasco-Vargas, "On a Rice theorem for dynamical properties of SFTs on groups", Archiv der Mathematik 124 (2025), no. 6, 591–603, https://doi.org/10.1007/s00013-025-02125-x; Section 2 of arXiv:2401.10347v3.

# Factorization of irreducible shadow polynomials for topological RNA structures

Han, Li and Reidys conjecture that, for every genus $g\ge 1$, the generating polynomial $I_g(z)$ of irreducible shadows of genus $g$ has $z^{2g}(1+z)^{2g}$ as a factor; this holds for the polynomials they list for $1\le g\le 8$.

**Diagrams and shadows.** A diagram is a set of arcs $(i,j)$, $i<j$, with distinct endpoints on a backbone $1,\dots,N$; viewed as a fatgraph it has a genus, as in [the genus of a linear chord diagram](genus.md). The shadow of a diagram is obtained by removing all noncrossing arcs, deleting isolated vertices and collapsing each maximal run of parallel arcs $(i,j),(i+1,j-1),\dots$ into a single arc; it has the same genus. A shadow of genus $g$ has between $2g$ and $6g-2$ arcs. A diagram is irreducible if any two of its arcs are joined by a sequence of arcs in which consecutive arcs cross.

**Polynomials.** Let $i_g(m)$ be the number of irreducible shadows of genus $g$ with $m$ arcs, and

$$I_g(z)=\sum_{m=2g}^{6g-2}i_g(m)\,z^m .$$

For example $I_1(z)=z^2(1+z)^2$ and $I_2(z)=z^4(1+z)^4(17+92z+96z^2)$.

**Conjecture.** For every $g\ge 1$, the polynomial $z^{2g}(1+z)^{2g}$ divides $I_g(z)$ in $\mathbb{Z}[z]$.

## What would settle it

A proof that $(1+z)^{2g}$ and $z^{2g}$ divide $I_g(z)$ for all $g$, for instance from the source's recursion for $I_g$ in terms of the Harer–Zagier generating functions; or a genus $g$ whose irreducible-shadow polynomial lacks the factor.

## Status

Status (as of 2026-12-12): Open problem as posed by Han, Li and Reidys (2014, end of Section 4 of arXiv:1112.4151v2). This page records the cited open problem and asserts no theorem or independent status certification beyond the cited sources.

The source writes: "We conjecture that the polynomial $I_g(z)$, for arbitrary $g$, has $z^{2g}(1+z)^{2g}$ as a factor", after computing $I_g(z)$ for $1\le g\le 8$ from a recursion (its Corollary 1) that uses the Harer–Zagier recurrence for chord diagrams of fixed genus. Shapes of genus-$g$ structures and the resulting generating functions are recorded on [the page on genus-filtered topological RNA structures](../rna-and-protein-structure-combinatorics/topological-rna-structures-of-fixed-genus/genus-filtered-topological-rna-structures-generating-functions-and-arc-statistics.md).

## Depends on

- [Genus of a linear chord diagram](genus.md)
- [Linear chord diagram](linear-chord-diagram.md)

## Proof depends on

None.

## Expansion

A formal statement defines linear chord diagrams and their genus, shadows (no noncrossing arcs, no isolated vertices, no two parallel consecutive arcs), irreducibility through the crossing relation, the counts $i_g(m)$ and the polynomial $I_g(z)$. The conjecture is the proposition that for every $g\ge 1$ there is $R_g\in\mathbb{Z}[z]$ with $I_g(z)=z^{2g}(1+z)^{2g}R_g(z)$.

## Sources

- H. S. W. Han, T. J. X. Li, C. M. Reidys, "Combinatorics of $\gamma$-structures", *Journal of Computational Biology* 21(8) (2014), 591–608. <https://doi.org/10.1089/cmb.2013.0128>; Section 2, Corollary 1 and the conjecture at the end of Section 4 of arXiv:1112.4151v2. <https://arxiv.org/abs/1112.4151v2>
- J. Harer, D. Zagier, "The Euler characteristic of the moduli space of curves", *Inventiones Mathematicae* 85(3) (1986), 457–485. <https://doi.org/10.1007/BF01390325>

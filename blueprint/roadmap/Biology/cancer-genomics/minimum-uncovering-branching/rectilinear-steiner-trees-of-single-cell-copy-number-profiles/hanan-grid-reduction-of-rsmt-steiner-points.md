# Hanan-grid reduction of RSMT Steiner points

This page asks where the Steiner points of a rectilinear Steiner minimum tree of observed tumour copy-number patterns can lie. The answer gives an exact search for a most parsimonious copy-number phylogeny a finite set of candidate unobserved states.

**Setting.** Let $S \subset \mathbb{Z}_{\ge 0}^d$ be the set of distinct copy-number patterns observed over $d$ probes. The weight of an edge between $x, y \in \mathbb{R}^d$ is the rectilinear distance $\|x - y\|_1 = \sum_{i=1}^d |x_i - y_i|$, the minimum number of single-gene gains and losses turning $x$ into $y$. A rectilinear Steiner minimum tree (RSMT) of $S$ is a tree of least total weight whose vertex set contains $S$ and possibly additional Steiner points. Observed patterns may be internal vertices (a sampled clone can be ancestral to another).

For each $P \in S$ and axis $i$, let $N(P, i)$ be the hyperplane through $P$ orthogonal to axis $i$. The union of all these hyperplanes is the Hanan grid of $S$. Let $I_H(S)$ be the set of points $Q$ with $Q_i \in \{P_i : P \in S\}$ for every $i$ (the intersection points of the Hanan grid).

**Theorem.** There is an RSMT of $S$ all of whose Steiner points lie in $I_H(S)$.

## Expansion

Intuitively, Snyder's theorem extends Hanan's two-dimensional grid argument: in an optimal rectilinear tree any Steiner coordinate not shared with a terminal can be slid along its axis toward a terminal coordinate without increasing length, since the length is piecewise linear in that coordinate.

## Sources

- S. A. Chowdhury, S. E. Shackney, K. Heselmeyer-Haddad, T. Ried, A. A. Schäffer, R. Schwartz, "Phylogenetic analysis of multiprobe fluorescence in situ hybridization data from tumor cell populations", Bioinformatics 29 (2013) i189–i198, Section 2.3, Theorem 1, <https://doi.org/10.1093/bioinformatics/btt205> (PMC3694640).

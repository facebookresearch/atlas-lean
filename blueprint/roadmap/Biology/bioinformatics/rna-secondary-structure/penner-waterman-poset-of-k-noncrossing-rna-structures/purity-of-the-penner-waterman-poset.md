# Purity of the Penner–Waterman poset

This page concerns the Penner–Waterman poset $\mathcal{P}^r_{f,k}$ of regular $k$-noncrossing RNA diagrams with $f$ free sites and tautology number at most $r$, ordered by arc suppression. It asks whether all maximal chains of this poset have the same length.

**Diagrams.** An RNA structure on bases $1, \dots, n$ is encoded by a diagram: arcs $(i, j)$ with $1 < j - i < n - 1$ join paired bases (so neither $(i,i+1)$ nor $(1,n)$ is an arc). A base in no arc is a *free site*. An arc covers the free sites strictly between its endpoints. The diagram is *$k$-noncrossing* if it has no $k + 1$ pairwise crossing arcs ($k = 1$: secondary structures; $k \ge 2$: pseudoknots), and *binary* if each base lies in at most one arc. A diagram is *regular* if no two crossing arcs are both incident with the same interval of consecutive non-free sites.

**Penner–Waterman poset.** For $k \ge 1$, $f \ge 3$ and $r \ge 0$, let $\mathcal{P}^r_{f,k}$ be the set of regular *proper* $k$-noncrossing diagrams (binary, with at least one arc, every arc covering at least one but not all of the free sites) with exactly $f$ free sites and *tautology number* $r(S)=p(S)+q(S)\le r$, where $q(S)$ is the number of *tiny* arcs (arcs covering exactly one free site) and $p(S)=\sum_{\mathcal C}(|\mathcal C|-1)$, summed over the classes $\mathcal C$ of *parallel* arcs (arcs covering the same set of free sites), counts the arcs beyond the first in each class (the empty diagram is not an element). In all cases $r(S)=0$ exactly when $S$ has no tiny and no parallel arcs. The poset is ordered by *arc suppression* (deleting an arc together with its two endpoints). For $k = 1$ this poset is Penner and Waterman's poset $\mathcal{P}^r_f$ of secondary structures.

**Chains.** A *chain* in a poset is a totally ordered subset $x_0 < x_1 < \dots < x_t$, of *length* $t$; it is *maximal* if no element of the poset can be added to it while keeping it totally ordered. A poset is *pure* if all its maximal chains have the same finite length.

**Theorem.** Let $f \ge 3$, $k \ge 1$ and $f \ge 2k$. For every $r \ge 0$, $\mathcal{P}^r_{f,k}$ is pure: every maximal chain has exactly $N = k(2f - 2k + 1) + r - f - 1$ elements, so its length, the rank in the usual sense, is $N - 1$. Since minimal elements have one arc and each cover relation adds one arc, $N$ is also the largest number of arcs in a diagram of $\mathcal{P}^r_{f,k}$. The source states $N$ as the rank; its proof counts the elements $S_1 \prec \dots \prec S_t$ of a maximal chain, and its Figure 2 ($f = 4$, $k = 1$: ten vertices, ten edges) shows chains of length $1 = N - 1$.

For $k = 1$ and $r = 0$ this gives $N = f - 2$ arcs (the diagonals of a triangulation of an $(f+1)$-gon) and chains of length $f - 3$.

For example, for $f = 4$, $k = 1$ and $r = 0$ the poset is isomorphic to the poset of triangulations of a pentagon: it has five one-arc diagrams and five two-arc diagrams, and every maximal chain consists of a one-arc diagram below a two-arc diagram.

## Expansion

A *block* is a maximal interval of non-free sites; with $f$ free sites there are $f + 1$ possible block positions, and each proper diagram (binary, every arc covering at least one but not all free sites) is mapped to a symmetric integer *block matrix* of order $f + 1$ encoding the incidences between blocks given by its arcs; two diagrams with the same block matrix differ only by a bijection of arcs preserving the free sites below each arc, and each class contains exactly one regular diagram. This gives a poset isomorphism between $\mathcal{P}^r_{f,k}$ and a poset of symmetric matrices, and for $r = 0$ further with the poset $\mathcal{S}_{f+1,k}$ of all (not necessarily binary) $k$-noncrossing diagrams of length $f + 1$.

## Sources

- V. Moulton, T. Wu, "Posets and spaces of $k$-noncrossing RNA structures", arXiv:2204.05934 (2022): Theorem 1.2 (Section 1; proved in Section 8). <https://doi.org/10.48550/arXiv.2204.05934> Published version: SIAM Journal on Discrete Mathematics 36 (2022) 1586–1611, <https://doi.org/10.1137/21m1413316>.

# Number of k-cut rearrangements of a circular genome

**Setting.** A signed, uni-chromosomal circular genome with $n$ oriented regions is represented in the position paradigm by a signed permutation $\sigma$ in the hyperoctahedral group $H_n \le \mathrm{Sym}(\{1, \dots, n, \bar 1, \dots, \bar n\})$. Rotations and flips of the circle form a dihedral subgroup $\mathcal{D}_n \le H_n$ of order $2n$, so a genome is a coset $\mathcal{D}_n\sigma$, and a rearrangement $\alpha \in H_n$ (a map from positions to positions) is taken up to the left action of $\mathcal{D}_n$: two rearrangements $\alpha, d\alpha$ with $d \in \mathcal{D}_n$ produce the same genome. With $c = (1, \dots, n)(\bar n, \dots, \bar 1)$ the successor of signed positions, which gives the next position on the circular genome, the set of cuts of $\alpha$, the positions $i$ such that $\alpha$ separates positions $i$ and $i+1 \pmod n$, is

$$\mathrm{cuts}(\alpha) = [n] \setminus \mathrm{Fix}\big([\alpha, c]\big), \qquad [\alpha, c] = \alpha^{-1}c^{-1}\alpha c,$$

and it depends only on the coset $\mathcal{D}_n\alpha$. Signed inversions of $1$ to $n - 1$ adjacent regions are exactly the rearrangements with $|\mathrm{cuts}(\alpha)| = 2$, signed transpositions those with $|\mathrm{cuts}(\alpha)| = 3$, while every block interchange (two segments swapped, with or without inverting either or both) whose two segments leave at least one region out has $|\mathrm{cuts}(\alpha)| \in \{2, 3, 4\}$, two exactly when both swapped adjacent segments are inverted (an inversion of their union); for $n \ge 4$, not every rearrangement with $4$ cuts is a block interchange. Lemma 4.6 of the source's arXiv preprint states these classes with no condition on the length of an inversion, on the two segments or on $n$, and prints $\{3, 4\}$ for block interchanges, where Lemma 4.6(iii) of the journal version gives $\{2, 3, 4\}$; the conditions above are derived in the Proof sketch.

**Proposition.** For $2 \le k \le n$, the number of cosets $\mathcal{D}_n\alpha \in H_n/\mathcal{D}_n$ with $|\mathrm{cuts}(\alpha)| = k$ is

$$\binom{n}{k}\,a(k), \qquad a(k) = (-1)^k + \sum_{i=0}^{k-1} (-1)^{k-1+i}\binom{k}{i+1}\, i!\, 2^i,$$

where $a(k)$ is OEIS sequence A061714, the number of pure $k$-opt moves of a cyclic tour.

## Proof sketch

Choosing which $k$ of the $n$ junctions are cut gives $\binom{n}{k}$. The $k$ resulting segments must then be reassembled into a circle, each segment possibly reversed, so that none of the $k$ original adjacencies is restored (otherwise fewer cuts would suffice). Fixing one segment, the others can be arranged in $(k-1)!$ orders with $2^{k-1}$ orientations; inclusion–exclusion over restored adjacencies yields the alternating sum $a(k)$, which coincides with the count of pure $k$-opt moves known from the travelling-salesman literature. For example $a(2) = 1$ (the only 2-cut move is an inversion) and $a(3) = 4$.

The conditions in the setting are derived here, not taken from the source. An inversion of all $n$ regions is a flip of the circle, which lies in $\mathcal{D}_n$ and has no cuts. When the two segments of a block interchange make up the whole circle, swapping them is a rotation and swapping and inverting both is a flip, both with no cuts, and inverting only one of them is the inversion of that segment, with two cuts: for $n = 3$, swapping $(1)$ and $(2, 3)$ gives $(2, 3, 1)$, a rotation of the reference. A cut set has at most $n$ elements, so for $n \le 3$ no rearrangement has $4$ cuts. For $n \ge 4$ a cut set of size $4$ is shared by $a(4) = 25$ cosets, as the source's Table 4 shows, while a block interchange with these four cuts swaps two opposite ones of the four arcs they cut, in one of $2 \cdot 2$ orders and with one of $4$ choices of inversions, so at most $16$ of the $25$ are block interchanges.

## Sources

- Joshua Stevenson, Venta Terauds and Jeremy Sumner, "Rearrangement Events on Circular Genomes", *Bulletin of Mathematical Biology* 85 (2023), 107, <https://doi.org/10.1007/s11538-023-01209-5>. Preprint version: arXiv:2202.01968 (2022), Section 4 (definition of the cut set, its commutator characterization, the classification lemma for inversions, transpositions and block interchanges, and the proposition counting $k$-cut cosets), <https://doi.org/10.48550/arXiv.2202.01968>.

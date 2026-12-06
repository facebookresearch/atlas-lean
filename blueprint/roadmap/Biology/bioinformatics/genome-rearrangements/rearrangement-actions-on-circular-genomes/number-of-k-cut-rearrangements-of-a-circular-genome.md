# Number of k-cut rearrangements of a circular genome

**Setting.** A signed, uni-chromosomal circular genome with $n \ge 1$ oriented regions is represented in the position paradigm by a signed permutation $\sigma$ in the hyperoctahedral group $H_n \le \mathrm{Sym}(\{1, \dots, n, \bar 1, \dots, \bar n\})$, the permutations of the signed positions that commute with $i \leftrightarrow \bar i$. The rotations $i \mapsto i + j$ and the flips $i \mapsto \overline{-j - i}$ of the circle, for $j$ modulo $n$, form a subgroup $\mathcal{D}_n \le H_n$, and a genome is a coset $\mathcal{D}_n\sigma$; a rearrangement $\alpha \in H_n$ (a map from positions to positions) is taken up to the left action of $\mathcal{D}_n$: two rearrangements $\alpha, d\alpha$ with $d \in \mathcal{D}_n$ produce the same genome. With $c = (1, \dots, n)(\bar n, \dots, \bar 1)$ the successor of signed positions, which gives the next position on the circular genome, the set of cuts of a permutation $\alpha$ of the signed positions is the set of positions $i \in [n]$ such that $\alpha$ separates positions $i$ and $i + 1 \pmod n$, that is, $\alpha(c(i)) \ne c(\alpha(i))$. A *signed inversion* is a rearrangement whose coset is that of the inversion of $1$ to $n - 1$ adjacent regions; a *signed transposition* one whose coset is that of the exchange of two adjacent segments, at most one of them inverted, leaving at least one region in place; and a *block interchange* one whose coset is that of the swap of two disjoint segments, with or without inverting either or both, that leave at least one region out. Write

$$a(k) = (-1)^k + \sum_{i=0}^{k-1} (-1)^{k-1+i}\binom{k}{i+1}\, i!\, 2^i .$$

**Theorem.**

1. $\mathcal{D}_n$ has order $2n$ and is isomorphic to the dihedral group of order $2n$.
2. For every permutation $\alpha$ of the signed positions, $\mathrm{cuts}(\alpha) = [n] \setminus \mathrm{Fix}\big([\alpha, c]\big)$ with $[\alpha, c] = \alpha^{-1}c^{-1}\alpha c$, and $\mathrm{cuts}(d\alpha) = \mathrm{cuts}(\alpha)$ for $\alpha \in H_n$ and $d \in \mathcal{D}_n$, so the cut set depends only on the coset $\mathcal{D}_n\alpha$.
3. A rearrangement $\alpha \in H_n$ has $|\mathrm{cuts}(\alpha)| = 2$ exactly when it is a signed inversion, and $|\mathrm{cuts}(\alpha)| = 3$ exactly when it is a signed transposition.
4. Every block interchange has $|\mathrm{cuts}(\alpha)| \in \{2, 3, 4\}$, and $|\mathrm{cuts}(\alpha)| = 2$ exactly when its two segments are adjacent around the circle, on either side, and both inverted; it is then the inversion of their union.
5. For $n \ge 4$, some $\alpha \in H_n$ with $|\mathrm{cuts}(\alpha)| = 4$ is not a block interchange.
6. For $2 \le k \le n$, the number of cosets $\mathcal{D}_n\alpha \in H_n/\mathcal{D}_n$ with $|\mathrm{cuts}(\alpha)| = k$ is $\binom{n}{k}\,a(k)$.
7. For $k \ge 1$, $a(k)$ is the number of cosets $\mathcal{D}_k\alpha \in H_k/\mathcal{D}_k$ whose $k$ junctions are all cut; in particular $a(2) = 1$ and $a(3) = 4$.

## Remarks

In the source (Stevenson, Terauds and Sumner, Section 4: Definition 4.1, Propositions 4.2, 4.5 and 4.7, Lemma 4.6), the cut set, its commutator form, its invariance and the count $\binom{n}{k}\,a(k)$ are stated as here (the source states the cut set and its commutator form for $\alpha \in H_n$). Lemma 4.6 of the source's arXiv preprint (v2) states the classes of inversions, transpositions and block interchanges with no condition on the length of an inversion, on the two segments or on $n$, allows one or more segments of a transposition to be inverted (the journal version: one of them), and prints $\{3, 4\}$ for block interchanges, where Lemma 4.6(iii) of the journal version gives $\{2, 3, 4\}$; the conditions in items 3 to 5 are derived in the Proof sketch.

The values $a(k)$ form OEIS sequence A061714, the number of pure $k$-opt moves of a cyclic tour, as the source observes before its Proposition 4.7.

## Proof sketch

Choosing which $k$ of the $n$ junctions are cut gives $\binom{n}{k}$. The $k$ resulting segments must then be reassembled into a circle, each segment possibly reversed, so that none of the $k$ original adjacencies is restored (otherwise fewer cuts would suffice). Fixing one segment, the others can be arranged in $(k-1)!$ orders with $2^{k-1}$ orientations; inclusion–exclusion over restored adjacencies yields the alternating sum $a(k)$, which coincides with the count of pure $k$-opt moves known from the travelling-salesman literature. For example $a(2) = 1$ (the only 2-cut move is an inversion) and $a(3) = 4$.

The conditions in items 3 to 5 are derived here, not taken from the source. An inversion of all $n$ regions is a flip of the circle, which lies in $\mathcal{D}_n$ and has no cuts. When the two segments of a block interchange make up the whole circle, swapping them is a rotation and swapping and inverting both is a flip, both with no cuts, and inverting only one of them is the inversion of that segment, with two cuts: for $n = 3$, swapping $(1)$ and $(2, 3)$ gives $(2, 3, 1)$, a rotation of the reference. A transposition whose two segments make up the whole circle is a rotation, a flip or an inversion of one segment, and one with both segments inverted is the inversion of their union, with two cuts. A cut set has at most $n$ elements, so for $n \le 3$ no rearrangement has $4$ cuts. For $n \ge 4$ a cut set of size $4$ is shared by $a(4) = 25$ cosets, as the source's Table 4 shows, while a block interchange with these four cuts swaps one of the $2$ pairs of opposite arcs among the four arcs they cut, with one of $4$ choices of inversions, so at most $8$ of the $25$ are block interchanges (in fact $7$, by enumeration for $n = 4, 5, 6$).

## Sources

- Joshua Stevenson, Venta Terauds and Jeremy Sumner, "Rearrangement Events on Circular Genomes", *Bulletin of Mathematical Biology* 85 (2023), 107, <https://doi.org/10.1007/s11538-023-01209-5>. Preprint version: arXiv:2202.01968v2 (2023), Section 4 (definition of the cut set, its commutator characterization, the classification lemma for inversions, transpositions and block interchanges, and the proposition counting $k$-cut cosets), <https://arxiv.org/abs/2202.01968v2>.

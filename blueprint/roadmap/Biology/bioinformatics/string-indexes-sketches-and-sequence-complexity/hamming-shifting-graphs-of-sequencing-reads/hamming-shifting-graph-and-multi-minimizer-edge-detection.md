# Hamming-shifting graph and multi-minimizer edge detection

**Graph.** For a set $R_S=\{r_1,\dots,r_m\}$ of distinct reads, the **mismatching distance** of $r_i,r_j$ is their Hamming distance when they are aligned without shift, and otherwise the number of mismatches in their overlap plus the (nonzero) shift offset. The Hamming-shifting graph $G_{HaS}(d,R_S)$ joins $r_i\ne r_j$ when this distance is at most $d$; nodes are labelled by duplicate counts and edges by the mismatching bases. Allowing only zero shifts gives the Hamming graph. For compression, edges are weighted by $w=3m_b+o_b$ ($m_b$ mismatches in the overlap, $o_b$ offset bases), each read is encoded against its parent in a minimum spanning forest (Kruskal), and only the root reads are stored in full.

**Edge detection by minimizers.** Reads are bucketed by shared $k$-minimizers (and $k$-maximizers) for several values $k_1,\dots,k_n$. Liu and Li's Hypothesis 1 is that every $k$-mer of a read of length $L$ is equally likely to be its smallest $k$-mer. If the best alignment of two reads has $s$ shifted bases and their overlap contains $t_i$ differing $k_i$-mers, Liu and Li take the probability that the two reads share the same $k_i$-minimizer to be (their Corollary 1, stated as following from Hypothesis 1; see the Expansion)

$$p(k_i)=\Bigl(\frac{L-k_i+1-(s+t_i)}{L-k_i+1}\Bigr)^2,$$

which does not increase with $k_i$ (see the Expansion). If the $n$ rounds of indexing are independent, as in Liu and Li's Proposition 1, and round $i$ detects the pair with probability $p(k_i)$, then, with $k_j=\max_ik_i$,

$$\mathbb P(\text{the pair shares at least one block})=1-\prod_{i=1}^n\bigl(1-p(k_i)\bigr)\ge1-\bigl(1-p(k_j)\bigr)^n ,$$

with equality iff all $p(k_i)$ are equal. Proposition 1 prints $>$; the correct bound is $\ge$ because $p(k_j)=\min_i p(k_i)$, with equality when all the probabilities coincide. For example $n=20$ and $p(k_j)=0.15$ give probability at least $0.961$.

## Expansion

Two reads sharing a minimizer share a common substring of length at least $k$, which anchors a cheap alignment within each bucket, so all-pairs comparison is avoided. The $k_i$-minimizer of each read is one of its $N = L-k_i+1$ $k_i$-mers, of which $C = L-k_i+1-(s+t_i)$ also lie unmodified in the other read. The product bound follows from independence across rounds. Since reads from deep sequencing are highly redundant, the resulting graph is extremely sparse, and encoding along its spanning forest yields 10–30% smaller files than previous read compressors.

Derived, not stated in the source: with the same order on $k_i$-mers in both reads, the two reads share their minimizer exactly when each read's minimizer is one of the $C$ common $k_i$-mers: if one read's minimizer is common, the other read's minimizer is at most it, and conversely. Hypothesis 1 gives each of these two events probability $C/N$, so $p(k_i) = (C/N)^2$ is the probability of sharing when, in addition, the two events are independent; Hypothesis 1 alone does not give it. Under a uniformly random order of distinct $k_i$-mers, which satisfies Hypothesis 1, the reads share their minimizer exactly when the smallest of the $2N - C$ $k_i$-mers of the two reads is common, with probability $C/(2N-C) \ge (C/N)^2$, equality holding only when $C = 0$ or $C = N$; for example, $N = 2$ and $C = 1$, with $k$-mer sets $\{a, b\}$ and $\{a, c\}$, give $1/3$, while $p = 1/4$.

Liu and Li state $p(k_i) > p(k_j)$ for $k_i < k_j$, from $t_i \le t_j$; neither holds in general ($t$ can decrease: two reads of length $2$ that differ at both positions, aligned without shift, have $t = 2$ for $k = 1$ and $t = 1$ for $k = 2$; and $p \equiv 1$ when the reads agree), but $p(k)$ does not increase with $k$: if the overlap's mismatch-free stretches have lengths $\ell_1, \ell_2, \dots$, the common $k$-mers number $\sum_m \max(0, \ell_m - k + 1)$, and each term divided by $L - k + 1$ does not increase with $k$, as $\ell_m \le L$.

## Sources

- Y. Liu and J. Li, "Hamming-shifting graph of genomic short reads: efficient construction and its application for compression", PLOS Computational Biology 17(7) (2021) e1009229, <https://doi.org/10.1371/journal.pcbi.1009229>, PMCID PMC8321399. Graph definition, Hypothesis 1, Corollary 1 and Proposition 1.

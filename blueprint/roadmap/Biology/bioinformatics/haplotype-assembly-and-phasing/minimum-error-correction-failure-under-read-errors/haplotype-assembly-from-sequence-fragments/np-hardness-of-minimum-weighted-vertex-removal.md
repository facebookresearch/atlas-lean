# NP-hardness of minimum weighted vertex removal

This page concerns the minimum weighted vertex removal problem on the compass graph used in haplotype assembly. It asks how hard it is to delete SNPs of least total weight so that the remaining read evidence gives a unique phasing of the SNPs that are left.

**SNP–fragment matrix.** Let $M$ be an $m \times n$ matrix over $\{0, 1, -\}$ whose rows are sequence fragments (reads with non-polymorphic bases removed) and whose columns are heterozygous SNPs. Here $M_{ik} \in \{0,1\}$ is the allele read by fragment $i$ at SNP $k$, and $M_{ik} = -$ if fragment $i$ does not cover SNP $k$.

**Compass graph.** The compass graph $G_C$ has a vertex per SNP and an edge $e = \{k, l\}$ whenever some fragment covers both SNPs. Let $n_{ab}(e)$ be the number of fragments reading alleles $a$ at $k$ and $b$ at $l$, and give $e$ the weight

$$w(e) = \big(n_{00}(e) + n_{11}(e)\big) - \big(n_{01}(e) + n_{10}(e)\big),$$

so $w(e) > 0$ favours the in-phase relation ($k$, $l$ carry equal alleles on each haplotype) and $w(e) < 0$ the out-of-phase relation. An edge is **decisive** when $w(e) \ne 0$, so that it has a majority-rule relation; a zero-weight edge carries no relation. A simple cycle of $G_C$ is **conflicting** when the relations on its edges determine no unique phasing of its vertices. The minimum weighted edge removal (MWER) problem removes a set of edges of $G_C$ of minimum total $|w|$ so that no conflicting cycle remains.

**Vertex removal.** Each SNP $k$ has a given weight $c_k$, the cost of removing it. For a set $L$ of SNPs, let $G_C - L$ be the graph obtained from $G_C$ by removing the vertices in $L$ and their edges. The minimum weighted vertex removal (MWVR) problem asks for a set $L$ such that $\sum_{k \in L} c_k$ is minimal, every edge of $G_C - L$ is decisive, and choosing the majority-rule relation on each edge of $G_C - L$ gives a unique phasing of $G_C - L$.

**Theorem.** MWVR, the analogous minimum weighted vertex removal problem, is NP-hard.

## Expansion

This result justifies heuristics that work on a spanning-tree cycle basis of $G_C$.

## Sources

- D. Aguiar and S. Istrail, "Haplotype assembly in polyploid genomes and identical by descent shared tracts", Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 1, <https://doi.org/10.1093/bioinformatics/btt213>, PMCID: PMC3694639.

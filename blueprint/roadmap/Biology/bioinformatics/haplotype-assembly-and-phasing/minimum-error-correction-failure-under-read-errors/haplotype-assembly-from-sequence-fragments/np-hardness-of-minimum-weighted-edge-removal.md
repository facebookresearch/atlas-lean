# NP-hardness of minimum weighted edge removal

This page concerns the minimum weighted edge removal problem on the compass graph used in haplotype assembly. It asks how hard it is to delete edges of least total weight so that the remaining read evidence gives a unique phasing of the SNPs.

**SNP–fragment matrix.** Let $M$ be an $m \times n$ matrix over $\{0, 1, -\}$ whose rows are sequence fragments (reads with non-polymorphic bases removed) and whose columns are heterozygous SNPs. Here $M_{ik} \in \{0,1\}$ is the allele read by fragment $i$ at SNP $k$, and $M_{ik} = -$ if fragment $i$ does not cover SNP $k$. Fragments $i \ne j$ are in **fragment conflict** if

$$\exists\, k:\ M_{ik} \ne -,\ M_{jk} \ne -,\ M_{ik} \ne M_{jk}.$$

The **fragment conflict graph** $G_F$ has a vertex per fragment and an edge per conflicting pair.

**Compass graph.** The compass graph $G_C$ has a vertex per SNP and an edge $e = \{k, l\}$ whenever some fragment covers both SNPs. Let $n_{ab}(e)$ be the number of fragments reading alleles $a$ at $k$ and $b$ at $l$, and give $e$ the weight

$$w(e) = \big(n_{00}(e) + n_{11}(e)\big) - \big(n_{01}(e) + n_{10}(e)\big),$$

so $w(e) > 0$ favours the in-phase relation ($k$, $l$ carry equal alleles on each haplotype) and $w(e) < 0$ the out-of-phase relation. Any spanning tree of a connected $G_C$ whose edges all have nonzero weight determines a unique phasing by propagating majority-rule edge relations (a zero-weight edge carries no relation). A simple cycle of $G_C$ is **conflicting** when the relations on its edges determine no unique phasing of its vertices: some edge of the cycle carries no relation, or two paths around it between the same vertices imply different phasings.

**Theorem.** The *minimum weighted edge removal* (MWER) problem, remove a set of edges of $G_C$ of minimum total $|w|$ so that no conflicting cycle remains, is NP-hard.

## Expansion

Hardness is shown by reduction from the problem of deleting the fewest edges of a graph $G$ to make it bipartite. Every graph is the fragment conflict graph of some SNP–fragment matrix (one fragment per vertex and, for each edge, a new SNP read with opposite alleles by its two endpoints); for that matrix $G_C$ is the line graph of $G_F$ (Lemma 4), every odd simple cycle of $G_F$ yields a conflicting simple cycle of $G_C$ and every conflicting simple cycle of $G_C$ contains an odd cycle of $G_F$ (Lemmas 2-3), and so $G_C$ has no conflicting cycle exactly when $G_F$ is bipartite (Corollary 1). The correspondence is not one-to-one, although Lemma 2 says "exactly one": for a triangle and a $4$-cycle sharing one fragment vertex, $G_F$ has one odd cycle while $G_C$ has seven conflicting simple cycles. Subdividing edges and assigning large weights to clique edges created by high-degree vertices makes an optimal MWER solution delete only edges that encode edges of $G$. This result justifies heuristics that work on a spanning-tree cycle basis, repeatedly removing low-$|w|$ edges from conflicting basis cycles.

## Sources

- D. Aguiar and S. Istrail, "Haplotype assembly in polyploid genomes and identical by descent shared tracts", Bioinformatics 29 (2013), i352–i360, Section 3.1, Theorem 2, <https://doi.org/10.1093/bioinformatics/btt213>, PMCID: PMC3694639.
- R. Lippert, R. Schwartz, G. Lancia and S. Istrail, "Algorithmic strategies for the single nucleotide polymorphism haplotype assembly problem", Briefings in Bioinformatics 3 (2002), 23–31.

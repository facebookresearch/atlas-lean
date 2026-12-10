# Conflicting cycles in the compass graph

This page concerns the compass graph of a SNP–fragment matrix in haplotype assembly. It asks which simple cycles of that graph are conflicting, so that the read evidence on their edges gives no unique phasing of their SNPs, and how the signs of the edge weights show this.

**SNP–fragment matrix.** Let $M$ be an $m \times n$ matrix over $\{0, 1, -\}$ whose rows are sequence fragments (reads with non-polymorphic bases removed) and whose columns are heterozygous SNPs. Here $M_{ik} \in \{0,1\}$ is the allele read by fragment $i$ at SNP $k$, and $M_{ik} = -$ if fragment $i$ does not cover SNP $k$. A phasing of a set of SNPs assigns to each of them its allele on each of the two haplotypes.

**Compass graph.** The compass graph $G_C$ has a vertex per SNP and an edge $e = \{k, l\}$ whenever some fragment covers both SNPs. Let $n_{ab}(e)$ be the number of fragments reading alleles $a$ at $k$ and $b$ at $l$, and give $e$ the weight

$$w(e) = \big(n_{00}(e) + n_{11}(e)\big) - \big(n_{01}(e) + n_{10}(e)\big),$$

so $w(e) > 0$ favours the in-phase relation ($k$, $l$ carry equal alleles on each haplotype) and $w(e) < 0$ the out-of-phase relation. Each edge of nonzero weight carries its majority-rule relation, and a zero-weight edge carries no relation. A path of $G_C$ gives a phasing of its vertices by composing the relations on its edges.

**Conflicting cycle.** A simple cycle of $G_C$ is **non-conflicting** when the relations on its edges determine a unique phasing of its vertices, so that every path in the cycle through the same set of vertices gives the same phasing. It is **conflicting** when there is no unique phasing: some edge of the cycle carries no relation, or two paths around it between the same vertices imply different phasings.

**Proposition.** A simple cycle of $G_C$ is conflicting if and only if it contains an edge of weight $0$ or an odd number of edges of negative weight.

## Expansion

Composing relations around a cycle multiplies signs: an in-phase edge acts as $+1$, an out-of-phase edge as $-1$, and a cycle is consistent exactly when the product is $+1$, i.e. when the number of negative edges is even; a zero-weight edge gives no relation at all.

## Sources

- D. Aguiar and S. Istrail, "Haplotype assembly in polyploid genomes and identical by descent shared tracts", Bioinformatics 29 (2013), i352–i360, Section 2.1, <https://doi.org/10.1093/bioinformatics/btt213>, PMCID: PMC3694639.
- D. Aguiar and S. Istrail, "HapCompass: a fast cycle basis algorithm for accurate haplotype assembly of sequence data", Journal of Computational Biology 19 (2012), 577–590, <https://doi.org/10.1089/cmb.2012.0084>.

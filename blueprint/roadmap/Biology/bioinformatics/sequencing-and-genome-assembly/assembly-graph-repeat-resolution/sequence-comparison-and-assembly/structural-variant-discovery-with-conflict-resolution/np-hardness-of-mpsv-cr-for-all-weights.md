# NP-hardness of MPSV-CR for all weights

This page asks how hard it is to solve MPSV-CR exactly. The problem is to choose a non-conflicting set of structural-variant clusters that best trades the number of selected clusters against the number of discordant reads they leave unexplained, for any positive weights.

**Setting.** Let $R = \{pe_1, \dots, pe_m\}$ be discordant paired-end reads, each with a finite set of candidate alignments. Let $\mathrm{MC} = \{V_1, \dots, V_n\}$ be candidate structural-variant (SV) clusters, each a set of alignments implying one SV (deletion, insertion, inversion, or a transposon insertion from a known mobile-element family). Cluster $V$ *covers* $pe$ if it contains one of the alignments of $pe$. Two clusters *conflict* in a haploid genome if one implied SV makes the other cluster's reads incoherent. The *conflict hypergraph* $\mathrm{CG}$ has vertex set $\mathrm{MC}$ and one hyperedge for each triple of pairwise conflicting clusters (diploid case). In the haploid case it is the ordinary conflict graph whose edges are conflicting pairs. A subset $\mathrm{SC} \subseteq \mathrm{MC}$ is *satisfiable* if it contains no (hyper)edge of $\mathrm{CG}$. In the haploid case these are exactly the independent sets of the conflict graph. Let $\delta(\mathrm{SC}, pe) = 1$ if no cluster of $\mathrm{SC}$ covers $pe$ and $0$ otherwise. For weights $k, l > 0$, the MPSV-CR problem asks for a satisfiable $\mathrm{SC}$ minimizing

$$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe \in R} \delta(\mathrm{SC}, pe).$$

**Theorem.** For every $k, l > 0$, MPSV-CR is NP-hard.

## Expansion

This follows by a reduction from minimum set cover.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler, S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010) i350–i357, Section 4.2.1, <https://doi.org/10.1093/bioinformatics/btq216> (PMC2881400).

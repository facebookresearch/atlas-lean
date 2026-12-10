# Conflict-free MPSV-CR is minimum set cover

This page looks at MPSV-CR, the parsimony problem of choosing structural-variant clusters that explain discordant paired-end reads. It covers the special case where no clusters conflict and an uncovered read costs more than a selected cluster.

**Setting.** Let $R = \{pe_1, \dots, pe_m\}$ be discordant paired-end reads, each with a finite set of candidate alignments. Let $\mathrm{MC} = \{V_1, \dots, V_n\}$ be candidate structural-variant (SV) clusters, each a set of alignments implying one SV (deletion, insertion, inversion, or a transposon insertion from a known mobile-element family). Cluster $V$ *covers* $pe$ if it contains one of the alignments of $pe$. Two clusters *conflict* in a haploid genome if one implied SV makes the other cluster's reads incoherent. The *conflict hypergraph* $\mathrm{CG}$ has vertex set $\mathrm{MC}$ and one hyperedge for each triple of pairwise conflicting clusters (diploid case). In the haploid case it is the ordinary conflict graph whose edges are conflicting pairs. A subset $\mathrm{SC} \subseteq \mathrm{MC}$ is *satisfiable* if it contains no (hyper)edge of $\mathrm{CG}$. Let $\delta(\mathrm{SC}, pe) = 1$ if no cluster of $\mathrm{SC}$ covers $pe$ and $0$ otherwise. For weights $k, l > 0$, the MPSV-CR problem asks for a satisfiable $\mathrm{SC}$ minimizing

$$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe \in R} \delta(\mathrm{SC}, pe).$$

Minimum set cover here asks for a smallest $\mathrm{SC} \subseteq \mathrm{MC}$ that covers every read that some cluster covers. An algorithm approximates it within $O(\log m)$ if the set it returns has at most $O(\log m)$ times as many clusters as a smallest such set. The greedy algorithm repeatedly adds the cluster that covers the most reads not yet covered.

**Proposition.** If $\mathrm{CG}$ has no hyperedges and $l > k$, every optimal $\mathrm{SC}$ covers every read that some cluster covers, and among such sets it minimizes $|\mathrm{SC}|$: the problem is then minimum set cover (the conflict-free MPSV problem), approximable within $O(\log m)$ by the greedy algorithm.

## Expansion

Suppose some coverable read is uncovered. Adding one cluster that covers it raises the cost by $k$ and lowers it by at least $l > k$, so an optimal solution leaves no coverable read uncovered. The remaining objective $k|\mathrm{SC}|$ is the set-cover objective.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler, S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010) i350–i357, Section 4 (introduction), <https://doi.org/10.1093/bioinformatics/btq216> (PMC2881400).

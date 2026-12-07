# Inapproximability of haploid MPSV-CR

This page asks how well MPSV-CR on a haploid genome can be approximated in polynomial time. In that problem the selected structural-variant clusters must form an independent set of the conflict graph, and the cost weighs clusters against unexplained reads.

**Setting.** Let $R = \{pe_1, \dots, pe_m\}$ be discordant paired-end reads, each with a finite set of candidate alignments. Let $\mathrm{MC} = \{V_1, \dots, V_n\}$ be the $n$ candidate structural-variant (SV) clusters, each a set of alignments implying one SV (deletion, insertion, inversion, or a transposon insertion from a known mobile-element family). Cluster $V$ *covers* $pe$ if it contains one of the alignments of $pe$. Two clusters *conflict* in a haploid genome if one implied SV makes the other cluster's reads incoherent. In the haploid case the conflict structure $\mathrm{CG}$ is the ordinary conflict graph on $\mathrm{MC}$, whose edges are conflicting pairs. A subset $\mathrm{SC} \subseteq \mathrm{MC}$ is *satisfiable* if it contains no edge of $\mathrm{CG}$, so the satisfiable sets are exactly the independent sets of the conflict graph. Let $\delta(\mathrm{SC}, pe) = 1$ if no cluster of $\mathrm{SC}$ covers $pe$ and $0$ otherwise. For weights $k, l > 0$, the MPSV-CR problem asks for a satisfiable $\mathrm{SC}$ minimizing

$$g(\mathrm{SC}) = k\,|\mathrm{SC}| + l \sum_{pe \in R} \delta(\mathrm{SC}, pe).$$

An algorithm approximates MPSV-CR within a factor $n^{1 - \varepsilon}$ if it always returns a satisfiable $\mathrm{SC}$ whose cost $g(\mathrm{SC})$ is at most $n^{1 - \varepsilon}$ times the minimum cost. $\mathrm{P}$ and $\mathrm{NP}$ are the classes of decision problems that can be solved, and whose solutions can be verified, in polynomial time.

**Theorem.** For no constant $\varepsilon > 0$ can MPSV-CR on a haploid genome be approximated within a factor $n^{1 - \varepsilon}$ in polynomial time, unless $\mathrm{P} = \mathrm{NP}$.

## Expansion

This follows by a reduction that encodes independent sets of the conflict graph. So the conflict constraint alone already makes the problem as hard to approximate as maximum independent set.

## Sources

- F. Hormozdiari, I. Hajirasouliha, P. Dao, F. Hach, D. Yorukoglu, C. Alkan, E. E. Eichler, S. C. Sahinalp, "Next-generation VariationHunter: combinatorial algorithms for transposon insertion discovery", Bioinformatics 26 (2010) i350–i357, Theorem 4.1, <https://doi.org/10.1093/bioinformatics/btq216> (PMC2881400).

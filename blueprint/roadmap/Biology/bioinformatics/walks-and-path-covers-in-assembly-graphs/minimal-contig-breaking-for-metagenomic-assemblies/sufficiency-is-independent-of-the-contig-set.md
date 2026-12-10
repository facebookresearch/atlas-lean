# Sufficiency is independent of the contig set

This page relates two ways of saying that a set of cut points makes misassembled contigs agree with the true genomes. One way compares the assembled contigs with every plausible ground truth. The other way compares the plausible ground truths with each other.

**Setting.** Let $G=(V,E)$ be a directed multigraph with $m$ sources and $m$ sinks in which every other vertex has equal in- and out-degree; it models a fully contracted de Bruijn graph of assembled contigs, with vertices the repeat-free segments and edges the junctions where a contig might be misassembled. A *feasible ground truth* is a set of $m$ edge-disjoint source-to-sink trails partitioning $E$; let $\mathcal G_T$ be the set of all of them (the assembled contig set $C$ is one). For a trail set $g$ and $R\subseteq E$, $g\setminus R$ denotes the trails cut at the edges of $R$. Trail sets $T_1,T_2$ are *consistent* if every trail of $T_1$ is contained in a trail of $T_2$ and vice versa. $R$ is a *sufficient breaking set* if $g_1\setminus R$ and $g_2\setminus R$ are consistent for all $g_1,g_2\in\mathcal G_T$; breaking the contigs at $R$ then leaves only junctions that every plausible genome agrees on.

**Proposition.** $R$ makes $C\setminus R$ consistent with $g\setminus R$ for every $g\in\mathcal G_T$ iff $R$ is a sufficient breaking set; so sufficiency does not depend on which ground truth produced the contigs.

## Sources

- Lam KK, Hall R, Clum A, Rao S, "BIGMAC : breaking inaccurate genomes and merging assembled contigs for long read metagenomic assembly", BMC Bioinformatics 2016 Oct 28;17:435, Proposition 1, <https://doi.org/10.1186/s12859-016-1288-y>, PMCID PMC5084376.

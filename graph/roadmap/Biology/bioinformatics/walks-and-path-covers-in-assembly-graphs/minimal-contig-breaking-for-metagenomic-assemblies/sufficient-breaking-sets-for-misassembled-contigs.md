# Sufficient breaking sets for misassembled contigs

**Setting.** Let $G=(V,E)$ be a finite directed multigraph with disjoint sets of $m$ sources and $m$ sinks, in which every source has in-degree $0$, every sink has out-degree $0$, and every other vertex has equal in- and out-degree; it models a fully contracted de Bruijn graph of assembled contigs, with vertices the repeat-free segments and edges the junctions where a contig might be misassembled. A *feasible ground truth* is a set of $m$ edge-disjoint source-to-sink trails partitioning $E$; let $\mathcal G_T$ be the set of all of them (the assembled contig set $C$ is one). For a trail set $g$ and $R\subseteq E$, $g\setminus R$ denotes the trails cut at the edges of $R$. Trail sets $T_1,T_2$ are *consistent* if every trail of $T_1$ is contained in a trail of $T_2$ and vice versa, where trails are compared as vertex sequences, ignoring which of several parallel edges they use. $R$ is a *sufficient breaking set* if $g_1\setminus R$ and $g_2\setminus R$ are consistent for all $g_1,g_2\in\mathcal G_T$; breaking the contigs at $R$ then leaves only junctions that every plausible genome agrees on.

**Algorithm (Eq. 2).** With a Boolean $b_e$ per edge, choose a minimum-cardinality set $R=\{e:b_e\}$ satisfying

$$\Phi(b)=\bigwedge_{v:\ |\mathrm{Pred}(v)|\ge2,\ |\mathrm{Succ}(v)|\ge2}\Big(\bigwedge_{e\in\mathrm{In}(v)}b_e\ \vee\ \bigwedge_{e\in\mathrm{Out}(v)}b_e\Big),$$

i.e. at every vertex with at least two distinct predecessors and two distinct successors, cut all incoming or all outgoing edges.

**Proposition 3.** If $G$ is fully contracted (no edge $u\to v$ has $|\mathrm{Succ}(u)|=1$ and $|\mathrm{Pred}(v)|=1$) and at least one feasible ground truth exists, a minimum-cardinality solution $R$ of Eq. 2 is a sufficient breaking set.

**Proposition 4.** If moreover $G$ is a DAG without parallel edges, the minimum-cardinality solution of Eq. 2 is a sufficient breaking set of optimal (minimum) cardinality.

## Remarks

The source's claims beyond the statement above. $R$ makes $C\setminus R$ consistent with $g\setminus R$ for every $g\in\mathcal G_T$ iff $R$ is a sufficient breaking set; so sufficiency does not depend on which ground truth produced the contigs (Lam, Hall, Clum and Rao 2016, section "Breaker: breaking inaccurate genome", Proposition 1). The problem of Eq. 2 decomposes over connected components (same section, after Eq. 2). On the running example with contigs $abcde$, $fbcg$, $hcdi$, breaking at the starts of all long repeats needs four cuts while the optimum, matching the min cut, is three (same section, Eq. 1, Proposition 2 and Fig. 3).

## Sources

- Lam KK, Hall R, Clum A, Rao S, "BIGMAC : breaking inaccurate genomes and merging assembled contigs for long read metagenomic assembly", BMC Bioinformatics 2016 Oct 28;17:435, problem formulation, Equations (2)-(3) and Propositions 1-4, <https://doi.org/10.1186/s12859-016-1288-y>, PMCID PMC5084376.

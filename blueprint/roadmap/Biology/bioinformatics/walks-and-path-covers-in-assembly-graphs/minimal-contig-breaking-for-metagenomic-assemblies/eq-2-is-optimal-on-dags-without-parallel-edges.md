# Eq. 2 is optimal on DAGs without parallel edges

This page asks whether the cut set chosen by the Boolean program Eq. 2 for breaking misassembled contigs uses as few cuts as possible. It looks at the case where the contig graph is fully contracted, acyclic and has no parallel edges.

**Setting.** Let $G=(V,E)$ be a directed multigraph with $m$ sources and $m$ sinks in which every other vertex has equal in- and out-degree; it models a fully contracted de Bruijn graph of assembled contigs, with vertices the repeat-free segments and edges the junctions where a contig might be misassembled. $G$ is *fully contracted* when it has no contractable edge, that is, no edge $u\to v$ whose tail $u$ has a single successor and whose head $v$ has a single predecessor. A *DAG* is a directed graph with no directed cycle. *Parallel edges* are two or more edges that join the same ordered pair of vertices. A *feasible ground truth* is a set of $m$ edge-disjoint source-to-sink trails partitioning $E$; let $\mathcal G_T$ be the set of all of them. For a trail set $g$ and $R\subseteq E$, $g\setminus R$ denotes the trails cut at the edges of $R$. Trail sets $T_1,T_2$ are *consistent* if every trail of $T_1$ is contained in a trail of $T_2$ and vice versa. $R$ is a *sufficient breaking set* if $g_1\setminus R$ and $g_2\setminus R$ are consistent for all $g_1,g_2\in\mathcal G_T$. The *optimal (minimum) cardinality* is $\mathrm{OPT}=\min\{|R| : R\subseteq E \text{ is a sufficient breaking set}\}$.

For $v\in V$, $\mathrm{In}(v)$ and $\mathrm{Out}(v)$ are the sets of incoming and outgoing edges at $v$, and $\mathrm{Pred}(v)$ and $\mathrm{Succ}(v)$ are the sets of predecessor and successor vertices of $v$.

**Eq. 2.** With a Boolean $b_e$ per edge $e\in E$, choose a minimum-cardinality set $R=\{e:b_e\}$ satisfying

$$\Phi(b)=\bigwedge_{v:\ |\mathrm{Pred}(v)|\ge2,\ |\mathrm{Succ}(v)|\ge2}\Big(\bigwedge_{e\in\mathrm{In}(v)}b_e\ \vee\ \bigwedge_{e\in\mathrm{Out}(v)}b_e\Big),$$

i.e. at every vertex with at least two distinct predecessors and two distinct successors, cut all incoming or all outgoing edges.

**Proposition.** Let $G$ be fully contracted. If moreover $G$ is a DAG without parallel edges, the minimum-cardinality solution of Eq. 2 is a sufficient breaking set of optimal (minimum) cardinality.

## Expansion

At a vertex $v$ with two predecessors $x,x'$ and two successors $y,y'$, ground truths can route either $x\,v\,y$ and $x'\,v\,y'$ or the swapped pairs. For optimality in a DAG without parallel edges, this swap argument shows every sufficient breaking set must contain all in-edges or all out-edges of each such vertex, so Eq. 2's minimum is a lower bound. On the running example with contigs $abcde$, $fbcg$, $hcdi$, breaking at the starts of all long repeats needs four cuts while the optimum, matching the min cut, is three.

## Sources

- Lam KK, Hall R, Clum A, Rao S, "BIGMAC : breaking inaccurate genomes and merging assembled contigs for long read metagenomic assembly", BMC Bioinformatics 2016 Oct 28;17:435, Proposition 4, <https://doi.org/10.1186/s12859-016-1288-y>, PMCID PMC5084376.

# LP threshold rounding for alignment-conflict hypergraphs

**Theorem (4-approximation by threshold rounding).** Let $H = (V, E)$ be any finite hypergraph with $|e| \le 4$ for every $e \in E$ and vertex weights $w_v \ge 0$, and let $x^*$ be an optimal solution of the linear relaxation $\min \sum_{v \in V} w_v x_v$ subject to $\sum_{v \in e} x_v \ge 1$ for every $e \in E$ and $0 \le x_v \le 1$ for every $v \in V$. Let $S = \{v : x^*_v \ge 1/4\}$, and let $C \subseteq S$ be obtained by scanning $S$ in any order (the source scans in decreasing order of $x^*_v$) and keeping a vertex only if it covers a hyperedge not yet covered. Then $C$ is a vertex cover of $H$ and $w(C) \le 4\, w(C^{\mathrm{opt}})$, where $C^{\mathrm{opt}}$ is a minimum-weight vertex cover.

## Remarks

**The source's claims beyond the statement above.**

Pan et al., §3.1.1: when several genome assemblies are aligned to an optical map, let $a_{i,p}$ denote the alignment of contig $p$ to optical molecule $i$. Four alignments $a_{i,p}, a_{i,q}, a_{j,p}, a_{j,q}$ (two contigs on two molecules) are in **conflict** if their relative orientations disagree or the inter-contig distance on molecule $i$ differs significantly from that on molecule $j$; in a conflict at least one alignment is false. The **conflict hypergraph** $H = (V, E)$ has one vertex per alignment, weighted by its confidence $w_v \ge 0$, and one hyperedge per conflicting quadruple, so $|e| \le 4$ for every $e \in E$. Discarding a minimum-confidence set of alignments that resolves every conflict is the minimum-weight vertex cover problem on $H$:

$$\min \sum_{v \in V} w_v x_v \quad \text{s.t.} \quad \sum_{v \in e} x_v \ge 1 \ \ \forall e \in E, \qquad x_v \in \{0,1\}.$$

Pan et al., §3.1.1: in the reconciliation pipeline, connected components of the conflict hypergraph with at most twenty vertices are solved exactly by enumeration, and the rounding is applied only to larger components.

## Sources

- W. Pan, S. I. Wanamaker, A. M. V. Ah-Fong, H. S. Judelson, S. Lonardi, "Novo&Stitch: accurate reconciliation of genome assemblies via optical maps", Bioinformatics (2018), Section 3.1.1 (conflict hypergraph, integer program, Theorem 1) and Section 3.1.2 (Definition 2, Theorem 3). <https://doi.org/10.1093/bioinformatics/bty255> (PMC6022655)

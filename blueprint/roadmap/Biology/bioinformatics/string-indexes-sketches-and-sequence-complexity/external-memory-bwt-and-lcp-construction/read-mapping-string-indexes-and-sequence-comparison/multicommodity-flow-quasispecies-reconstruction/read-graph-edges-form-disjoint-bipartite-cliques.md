# Read graph edges form disjoint bipartite cliques

This page concerns the read graph that is built from the reads of overlapping amplicons for viral quasispecies reconstruction. It asks how the consistency edges between the reads of two consecutive amplicons are arranged in that graph.

An **amplicon** $A$ is a multiset of reads sharing start and end positions $\mathrm{start}(A) < \mathrm{end}(A)$ on the genome. Amplicons $A_1, \dots, A_m$ form an **overlapping set** if $\mathrm{start}(A_i) \le \mathrm{start}(A_{i+1}) < \mathrm{end}(A_i) \le \mathrm{end}(A_{i+1})$ for each $i$. For reads $r \in A_i$, $r' \in A_{i+1}$ write $r \prec r'$ if the suffix of $r$ of length $l_{i,i+1} = \mathrm{end}(A_i) - \mathrm{start}(A_{i+1}) + 1$ equals the prefix of $r'$ of that length; this is the consistency relation. The **read graph** $G$ has a vertex for each distinct read of each amplicon (stage $V_i$ for amplicon $A_i$), plus a source $s$ and sink $t$, edges $u \to v$ whenever $r_u \prec r_v$ (where $r_u$ is the read of vertex $u$), and edges $s \to V_1$ and $V_m \to t$. A **bipartite clique** is a set $C \subseteq V_i \cup V_{i+1}$ with every vertex of $C \cap V_i$ adjacent to every vertex of $C \cap V_{i+1}$.

**Lemma.** The consistency relation between consecutive amplicons $A_i, A_{i+1}$ partitions their edges into vertex-disjoint complete bipartite cliques of $G$.

## Expansion

If two reads of $A_i$ shared a successor in $A_{i+1}$ but not all successors, their common successor's prefix would have to be consistent with both while another successor's prefix is not, contradicting that consistency only depends on the length-$l_{i,i+1}$ overlap string; hence the consistency relation is a disjoint union of complete bipartite blocks indexed by overlap strings.

## Sources

- P. Skums, N. Mancuso, A. Artyomenko, B. Tork, I. Mandoiu, Y. Khudyakov, A. Zelikovsky, "Reconstruction of viral population structure from next-generation sequencing data using multicommodity flows", BMC Bioinformatics 14 (Suppl 9) (2013) S2, Methods ("AmpMCF algorithm"), Lemma 1, <https://doi.org/10.1186/1471-2105-14-S9-S2>, PMCID PMC3698000.

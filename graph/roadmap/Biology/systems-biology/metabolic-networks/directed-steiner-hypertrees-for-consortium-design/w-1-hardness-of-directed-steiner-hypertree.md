# W[1]-hardness of directed Steiner hypertree

This page is about the parameterized complexity of the directed Steiner hypertree problem, a minimum-weight hypergraph problem used to design microbial consortia. It asks what happens when the parameters measure the size of the sought solution rather than the input.

**Hypergraph model.** A metabolic network is a directed hypergraph $H = (V, A)$ with compounds $V$ and reactions $A$. Each hyperarc $a$ has a source set $\mathrm{src}(a)$ (substrates) and, without loss of generality, a single target. $\mathrm{tgt}(a)$ denotes its target set, and $\mathrm{tgt}(B)$ denotes the union of $\mathrm{tgt}(a)$ over a set $B$ of hyperarcs. A hyperarc with $b = |\mathrm{src}(a)| > 1$ is **tentacular** with $b$ tentacles. The **total spreadness** of a hypergraph is the sum of $|\mathrm{src}(a)|$ over its tentacular hyperarcs. For a set $A' \subseteq A$, it is the total spreadness of the hypergraph formed by $A'$ and the compounds involved in its hyperarcs. A sub-hypergraph $A' \subseteq A$ is **rooted** at $S \subseteq V$ if its hyperarcs can be ordered $a_1,\dots,a_m$ with $\mathrm{src}(a_i) \subseteq S \cup \mathrm{tgt}(\{a_1,\dots,a_{i-1}\})$ for all $i$.

**Directed Steiner hypertree problem (DSH).** The input is a directed hypergraph with nonnegative hyperarc weights, sources $S$ and targets $T$. The task is to find $A' \subseteq A$ rooted at $S$ of minimum total weight with $T \subseteq \mathrm{tgt}(A')$. The weight of $A'$ is the sum of the weights of its hyperarcs, and $|A'|$ is the number of its hyperarcs. W[1]-hardness is meant in the sense of parameterized complexity.

**Theorem.** DSH is W[1]-hard when parameterized by any combination of $|A'|$, the weight of $A'$, $|T|$, $|S|$ and the total spreadness of $A'$.

## Remarks

The source's claims beyond the statement above. For a consortium, the input hypergraph is the disjoint union of the networks of the worker organisms (weight $w_{\mathrm{worker}}$ per reaction), plus copies of foreign reactions inserted into each worker (weight $w_{\mathrm{other}}$), plus single-source arcs moving a compound between two workers (weight $w_{\mathrm{transition}}$) (section "Model adopted").

## Sources

- A. Julien-Laferrière, L. Bulteau, D. Parrot, A. Marchetti-Spaccamela, L. Stougie, S. Vinga, A. Mary, M.-F. Sagot, "A combinatorial algorithm for microbial consortia synthetic design", Scientific Reports 6 (2016) 29182, section "Model adopted", Definitions 1–3, Proposition 1, <https://doi.org/10.1038/srep29182>, PMCID PMC4931573.

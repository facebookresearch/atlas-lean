# One-target directed Steiner hypertree is NP-hard

This page is about how hard the directed Steiner hypertree problem is on a very restricted input class. The problem is a minimum-weight hypergraph problem used to design microbial consortia, and here the input has one target and very few multi-substrate reactions.

**Hypergraph model.** A metabolic network is a directed hypergraph $H = (V, A)$ with compounds $V$ and reactions $A$. Each hyperarc $a$ has a source set $\mathrm{src}(a)$ (substrates) and, without loss of generality, a single target. $\mathrm{tgt}(a)$ denotes its target set, and $\mathrm{tgt}(B)$ denotes the union of $\mathrm{tgt}(a)$ over a set $B$ of hyperarcs. A hyperarc with $b = |\mathrm{src}(a)| > 1$ is **tentacular** with $b$ tentacles. A sub-hypergraph $A' \subseteq A$ is **rooted** at $S \subseteq V$ if its hyperarcs can be ordered $a_1,\dots,a_m$ with $\mathrm{src}(a_i) \subseteq S \cup \mathrm{tgt}(\{a_1,\dots,a_{i-1}\})$ for all $i$.

**Directed Steiner hypertree problem (DSH).** The input is a directed hypergraph with nonnegative hyperarc weights, sources $S$ and targets $T$. The task is to find $A' \subseteq A$ rooted at $S$ of minimum total weight with $T \subseteq \mathrm{tgt}(A')$. On ordinary digraphs, a minimal solution is a forest of arborescences, and DSH is the directed Steiner tree problem.

**Theorem.** DSH is NP-hard even when $|T| = 1$ and $A$ contains a single tentacular hyperarc.

## Expansion

The proof reduces the directed Steiner tree problem. It adds a new target and one hyperarc from the Steiner terminals to that target. The proof is in the paper's supplement.

## Sources

- A. Julien-Laferrière, L. Bulteau, D. Parrot, A. Marchetti-Spaccamela, L. Stougie, S. Vinga, A. Mary, M.-F. Sagot, "A combinatorial algorithm for microbial consortia synthetic design", Scientific Reports 6 (2016) 29182, Proposition 2, <https://doi.org/10.1038/srep29182>, PMCID PMC4931573.

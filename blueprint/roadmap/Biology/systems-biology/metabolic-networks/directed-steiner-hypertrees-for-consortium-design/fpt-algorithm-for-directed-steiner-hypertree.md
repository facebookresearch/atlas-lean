# FPT algorithm for directed Steiner hypertree

This page is about solving the directed Steiner hypertree problem exactly. The problem is a minimum-weight hypergraph problem used to design microbial consortia. The page asks which input parameters, the number of targets and the tentacles of multi-substrate reactions, keep it tractable.

**Hypergraph model.** A metabolic network is a directed hypergraph $H = (V, A)$ with compounds $V$ and reactions $A$. Each hyperarc $a$ has a source set $\mathrm{src}(a)$ (substrates) and, without loss of generality, a single target. $\mathrm{tgt}(a)$ denotes its target set, and $\mathrm{tgt}(B)$ denotes the union of $\mathrm{tgt}(a)$ over a set $B$ of hyperarcs. A hyperarc with $b = |\mathrm{src}(a)| > 1$ is **tentacular** with $b$ tentacles. The **total spreadness** $k$ of $H$ is the sum of $|\mathrm{src}(a)|$ over its tentacular hyperarcs. A sub-hypergraph $A' \subseteq A$ is **rooted** at $S \subseteq V$ if its hyperarcs can be ordered $a_1,\dots,a_m$ with $\mathrm{src}(a_i) \subseteq S \cup \mathrm{tgt}(\{a_1,\dots,a_{i-1}\})$ for all $i$.

**Directed Steiner hypertree problem (DSH).** The input is a directed hypergraph with nonnegative hyperarc weights, sources $S$ and targets $T$. The task is to find $A' \subseteq A$ rooted at $S$ of minimum total weight with $T \subseteq \mathrm{tgt}(A')$. On ordinary digraphs, a minimal solution is a forest of arborescences, and DSH is the directed Steiner tree problem. A problem is fixed-parameter tractable in a parameter if it can be solved in time $f(p)$ times a polynomial in the input size, where $p$ is the parameter value and $f$ is a computable function.

**Theorem.** DSH is fixed-parameter tractable in the combined parameter $|T| + k$, with $k$ the total spreadness of the input.

## Expansion

The directed Steiner tree problem itself is fixed-parameter tractable in the number of targets. For tractability, fix an ordered subset $M$ of the tentacular hyperarcs used by an optimal solution. There are at most $2^k k!$ such orderings. Once $M$ is fixed, the substrates of the hyperarcs in $M$ join the targets as an extended target set $T'$ with $|T'| \le k + |T|$. The remaining ordinary arcs of an optimal solution form a minimum-weight forest covering $T'$, because minimality removes duplicate incoming arcs and non-target leaves. That forest's weight $SH_M(T')$ obeys a subset recursion. Either it is a single tree rooted at an allowed source, which is a directed Steiner tree instance computable in time FPT in $|T'|$, or it splits as $SH_M(Y') + SH_M(T'\setminus Y')$ over a proper subset $Y'$. Dynamic programming over the $2^{k+|T|}$ subsets, repeated for every ordering, gives the optimum $\min_M\, [\,w(M) + SH_M(T')\,]$.

## Sources

- A. Julien-Laferrière, L. Bulteau, D. Parrot, A. Marchetti-Spaccamela, L. Stougie, S. Vinga, A. Mary, M.-F. Sagot, "A combinatorial algorithm for microbial consortia synthetic design", Scientific Reports 6 (2016) 29182, Theorem 2, <https://doi.org/10.1038/srep29182>, PMCID PMC4931573.

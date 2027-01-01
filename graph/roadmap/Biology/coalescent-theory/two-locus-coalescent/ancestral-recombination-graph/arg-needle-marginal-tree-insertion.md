# ARG-Needle insertion in a marginal tree

The first haploid sample forms a single node at time zero over the whole genomic interval. For an insertion into an ancestral recombination graph with $n\ge 1$ samples, fix a position $x$. Its marginal tree is rooted, with leaves $1,\ldots,n$ at time zero and times $t(v)$ increasing strictly from child to parent. Write $v\to p$ for an edge from child $v$ to parent $p$.

Let $(i,T)$ be the threading instruction at $x$, with $1\le i\le n$ and $T>0$. Add a leaf $u$ labelled $n+1$ at time zero. On the path from leaf $i$ to the root, starting with $i$ itself, let $v$ be the last node with $t(v)\le T$. The **threading operation** at $x$ makes the following changes and leaves all other edges in place:

1. **Inside an edge.** If $t(v)<T$ and $v$ has parent $p$, replace $v\to p$ by $v\to w$ and $w\to p$ for a new node $w$ at time $T$. Add $u\to w$.
2. **Above the root.** If $t(v)<T$ and $v$ is the root, introduce a new root $w$ at time $T$ with edges $v\to w$ and $u\to w$.
3. **At a node.** If $t(v)=T$, add just $u\to v$. This case of the theoretical operation allows more than two children at one node.

## Depends on

- [Genome ARGs: interval-annotated inheritance graphs and their local trees](../genome-arg-interval-annotated-inheritance-graph.md)
- [ARG-Needle threading instruction](arg-needle-threading-instruction.md)

## Sources

- B. C. Zhang, A. Biddanda, Á. F. Gunnarsson, F. Cooper and P. F. Palamara, [*Biobank-scale inference of ancestral recombination graphs enables genealogical analysis of complex traits*](https://pmc.ncbi.nlm.nih.gov/articles/PMC10181934/), Nature Genetics 55 (2023), 768–776 (PMC10181934.1), Fig. 1 caption and Supplementary Note 1, pp. 3–4 (graph and marginal trees), pp. 5–6 (first sample) and p. 9 (step 3, cases 1–3).

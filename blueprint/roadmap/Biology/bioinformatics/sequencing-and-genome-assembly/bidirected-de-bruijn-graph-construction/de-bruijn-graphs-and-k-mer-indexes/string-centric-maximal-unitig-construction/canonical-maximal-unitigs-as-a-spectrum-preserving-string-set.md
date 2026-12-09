# Canonical maximal unitigs as a spectrum-preserving string set

**Notation.** Strings are over $\Sigma = \{A, C, G, T\}$. For a multiset $R$ of strings, $\mathrm{occ}(x, R)$ counts occurrences of $x$ (overlapping occurrences counted separately), $x^{-1}$ is the reverse complement, $\mathrm{occ}_{cn}(x, R) = \mathrm{occ}(x, R) + \mathrm{occ}(x^{-1}, R)$ if $x \ne x^{-1}$ and $\mathrm{occ}(x, R)$ otherwise, $\mathrm{app}_{cn}(x, R) = \min(1, \mathrm{occ}_{cn}(x, R))$, and $\mathrm{ends}_{k}(U) = \{\mathrm{pre}_{k}(x), \mathrm{suf}_{k}(x) : x \in U\}$.

**Definition 1 (canonical maximal unitigs).** Given a multiset $R$ of strings and integers $k \ge 2$, $a \ge 1$, a set $U$ of strings is the set of canonical maximal unitigs of $R$ with $k$-mer size $k$ and abundance threshold $a$ if:

0. every $x \in U$ has $|x| \ge k$, and $x \ne y^{-1}$ for all $x, y \in U$;
1. (same canonical $k$-mer set, with abundances) for every $q \in \Sigma^k$, $\mathrm{occ}_{cn}(q, R) \ge a$ if and only if $\mathrm{occ}_{cn}(q, U) \ge 1$;
2. (no spanning of branching nodes) for every $q \in \Sigma^{k-1}$, if $\mathrm{occ}_{cn}(q, U) > 1$ then $q$ and $q^{-1}$ appear only as a prefix or suffix of strings of $U$;
3. (maximality) for every $q \in \mathrm{ends}_{k-1}(U)$,

    $$\sum_{c \in \Sigma} \mathrm{app}_{cn}(q \cdot c, U) \ne 1 \quad \text{or} \quad \sum_{c \in \Sigma} \mathrm{app}_{cn}(c \cdot q, U) \ne 1.$$

Without reverse complements and with $a = 1$, these conditions describe exactly the maximal unitigs of the edge-centric de Bruijn graph of $R$ (nodes are $(k-1)$-mers, edges are the $k$-mers of $R$) when no connected component of that graph is a cycle whose nodes all have in- and out-degree one: unitigs are paths whose internal nodes have in- and out-degree one, and the maximal ones partition the $k$-mers of $R$. A component that is such a cycle is a maximal unitig, but every $(k-1)$-mer on it has exactly one successor and one predecessor, so condition 3 fails at the ends of every string spelling it, and no set $U$ satisfies the conditions. For example, $R = \{ACA\}$ with $k = 2$ gives the cycle $A \to C \to A$.

## Depends on

- [De Bruijn multigraph of a string](../../../de-bruijn-graph-genome-assembly/de-bruijn-edges.md)

## Expansion

Condition 1 makes $U$ a spectrum-preserving string set for the solid $k$-mers. Condition 2 forbids merging across a $(k-1)$-mer that occurs more than once in $U$, which is precisely a branching node, and also excludes two cyclic shifts of the same cycle. Condition 3 says an end of a unitig must be a source, a sink or a branching node, since otherwise the string could be extended by its unique neighbour. The string-centric form avoids bidirected-graph formalism and matches bottom-up algorithms that grow unitigs by $k$-mer membership queries.

## Remarks

The source introduces the conditions without reverse complements as "an equivalent string-centric definition of the set U of maximal unitigs", imposing maximality by stating "that a (k − 1)-mer is a prefix or a suffix of a unitig if and only if it is either branching, a sink, or a source" (Methods, "Preliminaries", before Definition 1). The equivalence fails for a component that is a cycle of nodes with in- and out-degree one, which the source's graph definition counts as a maximal unitig; the statement above excludes such components.

## Sources

- A. Cracco, A. I. Tomescu, "Extremely fast construction and querying of compacted and colored de Bruijn graphs with GGCAT", Genome Research 33(7) (2023) 1198-1207, Methods (Definition 1, Lemma 1, Theorem 1, unitig merging), <https://doi.org/10.1101/gr.277615.122> (PMC10538363).

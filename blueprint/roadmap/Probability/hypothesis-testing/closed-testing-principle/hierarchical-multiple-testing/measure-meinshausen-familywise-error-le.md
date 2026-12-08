# Meinshausen’s hierarchical procedure controls the familywise error at α|N|/m

Let $T$ be a
family of clusters (subsets of $\{1, \dots, m\}$) with levels $a_C$ and p-values $p_C$; the
hierarchical procedure rejects a cluster $C \in T$ when $p_D \le a_D$ for every $D \in T$ containing
$C$. Let $T$ be laminar, $\mu$ a measure, $H_0 \subseteq T$ the true-null clusters, all contained in
a set $N$ and with valid p-values, and use the levels $\alpha|C|/m$ with $\alpha \in [0, 1]$. Then
the $\mu$-measure of rejecting at least one true-null cluster is at most $\alpha|N|/m$; both
quotients are $0$ when $m = 0$. No independence assumption is needed.

## Sources

- Meinshausen (2008), §2.3, Theorem 1, gives the bound $\alpha$; the $\alpha|N|/m$ refinement follows here by applying the disjoint-cluster argument in (10)–(11) inside $N$.

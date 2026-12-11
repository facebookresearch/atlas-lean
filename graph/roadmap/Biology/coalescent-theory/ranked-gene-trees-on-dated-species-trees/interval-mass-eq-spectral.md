# Ranked Gene Tree Interval Mass Eq Spectral

Let $S$ be a dated species tree on $n$ labeled leaves, with divergence ages
$a_0\lt \cdots\lt a_{n-2}$ (youngest first), and let $G$ be a ranked history of $n$ labeled genes, the
order in which pairs of gene lineages merge. Let $e\lt n-2$ be a finite epoch of $S$: its populations
$P$ are the leaf sets of the species lineages after the first $e+1$ species mergers, and its
duration is $t=a_{e+1}-a_e$. Assume $q+m\lt n$ and that every gene lineage left after the first $q+m$
mergers of $G$ lies in some member of $P$. Let $r_j=\operatorname{totalRate}(P,G,q+j)$ be the
number of pairs of gene lineages lying in a common population of $P$ after $q+j$ mergers of $G$,
and let $I_P(q,m,t)$ be the ordered waiting-time integral: it integrates, over the times at which
mergers $q+1,\dots,q+m$ of $G$ occur in order within an interval of length $t$, the rate-one
density of each of these mergers against survival from every eligible pair, including final
survival up to $t$. Then $I_P(q,m,t)$ equals the spectral sum:

$$I_P(q,m,t)=\sum_{j=0}^m \frac{\exp(-r_jt)}{\prod_{0\le k\le m,\ k\ne j}(r_k-r_j)}.$$

$m=0$ gives ordinary survival, with denominator one.

## Sources

- Theorem 3, Eq. (4) of T. Stadler and J. H. Degnan, Algorithms Mol. Biol. 7 (2012) 7, doi 10.1186/1748-7188-7-7.

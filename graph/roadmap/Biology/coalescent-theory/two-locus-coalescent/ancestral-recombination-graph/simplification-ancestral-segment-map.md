# Ancestral-segment map in the simplification sweep

Let $V$ be the node set of a finite input tree sequence on $[0,L)$ with $L>0$, and let $U$ be a finite set of output-node labels. An ancestral-segment map assigns to each $v\in V$ a finite list of triples $(\ell_i,r_i,u_i)$, indexed by $1\leq i\leq m_v$, with $0\leq\ell_i<r_i\leq L$ and $u_i\in U$. The list is ordered by increasing left endpoint and satisfies $r_i\leq\ell_{i+1}$ for $1\leq i<m_v$, so its half-open intervals are pairwise disjoint and may touch. The empty list, $m_v=0$, records no ancestral segment for $v$. In the backward sweep, a triple in the list for $v$ records that $v$ carries the ancestry being traced from output node $u_i$ throughout $[\ell_i,r_i)$.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)

## Proof depends on

None.

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, doi:10.1371/journal.pcbi.1006581, section “Tree sequence simplification,” paragraph defining ancestral lineages and segments, p. 12.

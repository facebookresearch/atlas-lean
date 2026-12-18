# Ancestral-segment map in the simplification sweep

Let $V$ be the node set of a finite input tree sequence on $[0,L)$ with $L>0$, and let $U$ be a finite set of output-node labels. An ancestral-segment map assigns to each $v\in V$ a finite list of triples $(\ell_i,r_i,u_i)$, indexed by $1\leq i\leq m_v$, with $0\leq\ell_i<r_i\leq L$ and $u_i\in U$. The half-open intervals of one list need not be disjoint. Triples with different labels may overlap or even cover the same interval: if both ends of a full-span edge are samples, the parent node starts with a full-span triple of its own and receives another one from its child. Nor is an order part of the definition; a step of the sweep that needs the triples ordered by left endpoint imposes that order itself. The empty list, $m_v=0$, records no ancestral segment for $v$. In the backward sweep, a triple in the list for $v$ records that $v$ carries the ancestry being traced from output node $u_i$ throughout $[\ell_i,r_i)$.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)

## Proof depends on

None.

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, doi:10.1371/journal.pcbi.1006581, section “Tree sequence simplification,” paragraph defining ancestral lineages and segments, p. 12.

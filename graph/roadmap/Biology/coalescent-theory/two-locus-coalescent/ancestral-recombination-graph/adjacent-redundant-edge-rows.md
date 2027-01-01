# Redundant adjacent edge rows

On a genome with coordinate range $[0,L)$, where $L>0$, an edge row $(\ell,r,p,c)$ records that node $p$ is the parent of node $c$ throughout $[\ell,r)$. Two rows form a redundant adjacent pair if, in one order or the other, they are $(\ell,x,p,c)$ and $(x,r,p,c)$ for $0\leq\ell<x<r\leq L$ and the same distinct nodes $p$ and $c$. The single row for that parent–child relation over the combined interval is $(\ell,r,p,c)$.

## Depends on

- [Tree sequence tables](../../genomic-inference-of-genealogies-and-demography/tree-sequence-recording-and-simplification/tables.md)

## Proof depends on

None.

## Sources

- J. Kelleher, K. R. Thornton, J. Ashander and P. L. Ralph, Efficient pedigree recording for fast population genetics simulation, PLoS Comput. Biol. 14 (2018), e1006581, doi:10.1371/journal.pcbi.1006581, section “Tree sequence simplification,” property 4, p. 12.

# Pages and indexing

An entry has filtration degree $p$ and complementary degree $q$, so its total degree is $p+q$. This section uses the following conventions:

| Version | Differential on page $r$ | Change in total degree |
| --- | --- | --- |
| Homological | $d_r\colon E^r_{p,q}\to E^r_{p-r,q+r-1}$ | $-1$ |
| Cohomological | $d_r\colon E_r^{p,q}\to E_r^{p+r,q-r+1}$ | $+1$ |

The next page at a position is the kernel of its outgoing differential modulo the image of its incoming differential on the current page. An identically zero incoming map is different from an identically zero outgoing map: the first means no class is identified with zero by an incoming boundary, while the second means every class is a cycle at that step.

In the first quadrant, a homological entry $(p,q)$ has no outgoing differential when $r>p$ and no incoming differential when $r>q+1$. For example, from $(2,0)$ the map $d_2$ can go to $(0,1)$, but the putative incoming $d_2$ originates outside the quadrant. This lets you determine when individual entries stabilize even if there is no single page at which the entire sequence stabilizes.

## Depends on

- [Filtered complexes](filtered-complexes.md): the filtration supplies the first coordinate, and the chain or cochain degree supplies the total degree.
- [Exact couples](exact-couples.md): deriving the couple explains why each next page is the homology of the current one.

## Sources

- John McCleary, [*A User’s Guide to Spectral Sequences*](https://doi.org/10.1017/CBO9780511626289), second edition, for page conventions and interpreting differential diagrams.

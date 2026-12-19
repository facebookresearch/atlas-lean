# Ancestral admixture count of a population

**Definition (Maier et al., Appendix 1, §2.G, item 1, p. 43).** Let $G=(V,E)$ be a finite directed acyclic graph with vertex set $V$ and edge set $E$. Edges point from ancestors to descendants. The root $r$ is the unique vertex with no incoming edges, and leaf populations are the vertices with no outgoing edges. In the binary admixture convention, each nonroot vertex has one or two incoming edges. Let $A$ be the set of vertices with exactly two incoming edges; each such vertex represents one admixture event. Graphs with vertices of higher in-degree are outside this convention.

For a leaf population $X$, its ancestral admixture count is

$$n_G(X)=\bigl|\{v\in A : v\text{ lies on at least one directed path from }r\text{ to }X\}\bigr|.$$

A vertex on several such paths is counted only once. The feature that $X$ has admixed ancestry is the condition $n_G(X)>0$.

## Depends on

None.

## Sources

- R. Maier, P. Flegontov, O. Flegontova, U. Işıldak, P. Changmai and D. Reich, *On the limits of fitting complex models of population history to f-statistics*, eLife 12 (2023), e85492, <https://reich.hms.harvard.edu/sites/reich.hms.harvard.edu/files/inline-files/elife-85492-v2.pdf>, Introduction, pp. 1–2, and Appendix 1, §2.B, p. 39, for the graph convention; Appendix 1, §2.G, item 1, p. 43, for the ancestral-event count.

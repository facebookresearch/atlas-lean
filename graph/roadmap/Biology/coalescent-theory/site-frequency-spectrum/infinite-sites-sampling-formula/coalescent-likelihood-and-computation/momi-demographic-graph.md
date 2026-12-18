# Demographic graph with splits and admixture pulses

A demographic graph is a finite nonempty directed acyclic graph whose vertices are population segments. A split has one parent segment and two child segments; backward in time, both children enter the same parent. An admixture pulse has two ordered parent segments and one child segment; backward in time, each child lineage independently chooses the first parent with probability $p\in[0,1]$ and the second with probability $1-p$. The segments participating in any one event are distinct. The directed edges are exactly the pairs from a parent to a child at these events. At each event, the older endpoints of its children and the younger endpoints of its parents have the same date.

Every leaf segment, meaning a vertex with no outgoing edges, ends at a sampling time and has a positive integer sample count. The younger endpoint of every non-leaf segment is the unique event at which it is a parent. The older endpoint of every non-root segment is the unique event at which it is a child. A root segment, meaning a vertex with no incoming edges, has no finite older endpoint.

For a segment $v$ with two finite endpoints, write $\tau_v\ge 0$ for its duration and measure elapsed time $t$ backward from its younger endpoint. The segment carries a positive scaled size history $\eta_v(t)$ for $0\le t\le\tau_v$, or for all finite $t\ge 0$ if $v$ has no finite older endpoint. The reciprocal $1/\eta_v(t)$ is the backward-time coalescence rate of a pair of lineages in that segment.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Kamm, J. Terhorst, R. Durbin and Y. S. Song, "Efficiently inferring the demographic history of many populations with allele count data", J. Amer. Statist. Assoc. 115 (2020), 1472–1487, doi:10.1080/01621459.2019.1635482; bioRxiv doi:10.1101/287268, version posted March 23, 2018, Sections 2.1 and 3.2, Figure 1(b), and Appendix A.1.

# Space–stretch trade-off for routing tables in general networks

For routing schemes on connected n-vertex networks with fixed vertex names and port numbers, stretch k forces Ω(n^{1+1/(2k+4)}) bits of routing tables in total on some network, while hierarchical schemes with chosen O(log² n)-bit names achieve stretch O(k) with O(k³ n^{1+1/k} log n) bits.

**Theorem (Peleg and Upfal, 1989).** Consider connected networks with $n \ge 2$ vertices and unit edge lengths, in which every vertex labels its incident edges with distinct port numbers. A routing scheme stores a routing table at every vertex; a message from a source $s$ to a destination $t \ne s$ carries the destination's name and a header written by $s$ from its own table, and at every vertex the next port is a function of that vertex's table, the destination name and the header. The *stretch factor* is the maximum, over all pairs $s \ne t$, of the ratio between the length of the route used and $d(s, t)$. The memory counted is the total number of bits of all routing tables.

1. (lower bound) For every integer $k \ge 1$, consider schemes in which the vertex names are fixed labels in $\{1, \dots, n\}$ given with the network, not chosen by the scheme, and the port numbers are also given with the network. There is an $n$-vertex network, with names and port numbers, on which every routing scheme of stretch factor $k$ stores a total of $\Omega(n^{1 + 1/(2k+4)})$ bits. Without fixing the names in this way the statement would be void: names chosen by the scheme could encode the whole network, and headers derived from them would make tables unnecessary.
2. (upper bound) For every integer $k \ge 1$ there is a family of hierarchical routing schemes for connected unit-cost networks, in which the scheme chooses the vertex names, of $O(\log^2 n)$ bits, that guarantees stretch factor $O(k)$, stores a total of $O(k^3 n^{1 + 1/k} \log n)$ bits in its tables and uses $O(\log n)$-bit headers.

## Expansion

The lower bound rests on networks without short cycles. Fix a host graph $G_0$ on $\{1, \dots, n\}$ with girth at least $2k + 5$ (graphs with this girth and this many edges exist by the probabilistic deletion method) and $\Omega(n^{1 + 1/(2k+4)})$ edges, and give every edge $uv$ of $G_0$ a port number at $u$ that depends only on $u$ and $v$, the same in every subgraph. Consider the networks $H$ obtained from $G_0$ by deleting edges, keeping $H$ connected (for instance, all spanning subgraphs containing a fixed spanning tree), with the inherited names and ports. If $uv$ is an edge of $H$, every other $u$–$v$ path has length at least the girth minus one, which exceeds $k$, so a scheme of stretch $k$ must send a message from $u$ to $v$ directly through the port of $uv$. If two such subgraphs $H \ne H'$, differing at an edge $uv \in H \setminus H'$, had identical tables at all vertices, then in $H'$ the vertex $u$ would send a message for $v$ through the port of $uv$, which does not exist in $H'$, so the scheme would fail on $H'$. Hence the collection of tables determines $H$, and since there are $2^{|E(G_0)| - (n - 1)} = 2^{\Omega(n^{1 + 1/(2k+4)})}$ such subgraphs, some $H$ needs that many bits in total. The upper bound is a hierarchical construction: the network is organized into levels of clusters, vertices receive hierarchical names of $O(\log^2 n)$ bits, and routing information is stored per level, which yields stretch $O(k)$ with $O(k^3 n^{1 + 1/k} \log n)$ bits in total.

Key unstated prerequisites needed before this node is ready for formalization:

- Routing schemes with tables, destination names, headers and port numbers, and the stretch factor.
- Name-dependent versus fixed-name models and which bits are counted.
- Dense graphs of large girth and the injectivity of the map from spanning subgraphs to table collections.
- Hierarchical clustering with chosen names for the upper bound.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Peleg and Eli Upfal, "A trade-off between space and efficiency for routing tables", *Journal of the ACM* 36(3), 1989, 510–530, [https://doi.org/10.1145/65950.65953](https://doi.org/10.1145/65950.65953) (main lower and upper bounds, stated in the abstract).

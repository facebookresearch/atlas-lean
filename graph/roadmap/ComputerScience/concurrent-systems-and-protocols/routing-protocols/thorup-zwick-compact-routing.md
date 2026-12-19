# Compact routing with stretch $4k-5$, or $2k-1$ after handshaking, using $\tilde O(n^{1/k})$-bit tables

For every integer $k \ge 2$, every weighted undirected $n$-vertex network has a routing scheme with $\tilde O(n^{1/k})$-bit routing tables, $o(k\log^2 n)$-bit labels and $o(\log^2 n)$-bit headers that routes along paths at most $4k-5$ times longer than shortest paths, and at most $2k-1$ times longer after one round of handshaking.

**Theorem (Thorup and Zwick, 2001).** Let $G = (V, E)$ be a connected undirected network with $n$ vertices and positive edge costs, with distance $\delta(u, v)$. A (labelled) routing scheme assigns to every vertex a routing table and a label; a packet sent to $v$ carries a header, and each vertex, using only its own table and the header, either delivers the packet or forwards it through one of its ports. The stretch is the maximum, over pairs $u \ne v$, of the cost of the route from $u$ to $v$ divided by $\delta(u, v)$. Port numbers are given with the network and are not chosen by the scheme (the fixed-port model), while labels are chosen by the preprocessing, which knows the whole network; $k$ is a fixed integer, the constants hidden below depending on $k$, and $n \ge 2$ (for $n = 1$ there is nothing to route). For every integer $k > 1$ there are routing schemes using $\tilde O(n^{1/k})$-bit routing tables at every vertex, $o(k \log^2 n)$-bit labels and $o(\log^2 n)$-bit headers that route directly with stretch $4k - 5$; moreover, after one round of handshaking, in which the source sends one message to the destination and receives one reply, carrying $o(\log^2 n)$ bits, they route with stretch $2k - 1$; the cost of the handshake messages is not counted in the stretch, which concerns only the route of the packet itself. Here $\tilde O$ hides factors polylogarithmic in $n$, and routing decisions take constant time. In particular ($k = 2$) there is a stretch-$3$ scheme with $\tilde O(\sqrt{n})$-bit tables, which the source also gives with headers of $(1 + o(1))\log_2 n$ bits.

## Expansion

The schemes reduce routing in $G$ to routing in trees. A shortest-path routing scheme for trees assigns every vertex a label of $(1 + o(1))\log_2 n$ bits from which, together with the local table, the port towards any destination is computed in constant time when the scheme may choose the port numbers; without that freedom, as in the general scheme where a link lies in many trees, tree labels of $o(\log^2 n)$ bits are used. For general graphs the authors' earlier clustering technique, built from sampled sets $V = A_0 \supseteq A_1 \supseteq \dots \supseteq A_k = \emptyset$ with bunches and clusters, produces a cover of $G$ by shortest-path trees with distinct sources such that every vertex lies in $O(n^{1/k}\log^{1-1/k} n)$ trees; every vertex $v$ stores the set $B_v$ of sources of its trees with its tree labels, and its label lists $k$ special sources, its centres $\mathrm{cent}_v[0], \dots, \mathrm{cent}_v[k-1]$, with $\mathrm{cent}_v[0] = v$.

To route from $u$ to $v$, let $i(u, v)$ be the least $i$ with $\mathrm{cent}_v[i] \in B_u$ and $w(u, v) = \mathrm{cent}_v[i(u, v)]$; from $v$'s label, $u$ computes $w(u, v)$ and routes in the tree with source $w(u, v)$, and $\delta(u, w(u,v)) + \delta(w(u,v), v) \le (4k-3)\,\delta(u, v)$. A refinement of this direct scheme gives stretch $4k - 5$. If $i(u, v) \le i(v, u)$ the same sum is at most $(2k-1)\,\delta(u, v)$, so one handshake, in which $u$ sends $i(u, v)$ and $w(u, v)$ to $v$ and $v$ replies with whichever of $w(u, v)$ and $w(v, u)$ has the smaller index, together with its own tree label in that tree, lets $u$ route with stretch $2k - 1$.

Key unstated prerequisites needed before this node is ready for formalization:

- The compact shortest-path routing scheme for trees with $(1 + o(1))\log_2 n$-bit labels and constant-time decisions.
- The tree cover from bunches and clusters: shortest-path trees with distinct sources, each vertex in $O(n^{1/k}\log^{1-1/k} n)$ trees, and the stretch inequality for the centre $w(u, v)$.
- The stretch analysis giving $4k-3$ for direct routing, its refinement to $4k-5$, and $2k-1$ with handshaking.
- The encoding of labels and headers within the stated bit bounds.

## Depends on

None.

## Proof depends on

None.

## Sources

- Mikkel Thorup and Uri Zwick, "Compact routing schemes", *Proceedings of the Thirteenth Annual ACM Symposium on Parallel Algorithms and Architectures (SPAA '01)*, 2001, 1–10, [https://doi.org/10.1145/378580.378581](https://doi.org/10.1145/378580.378581) (Theorem 4.1 and the abstract; Section 3 for the stretch-$3$ scheme; Appendix C for stretch $4k-5$).

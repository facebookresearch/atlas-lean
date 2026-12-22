# Message-passing GNNs and 1-WL color refinement

Consider two finite simple graphs, possibly on different vertex sets, with initial node features $x_v$
in a common countable set. The construction uses no enumeration of this set and also works for an
arbitrary shared feature set. Write $N(v)$ for the neighbours of $v$. A message-passing graph neural
network with $K\ge 0$ layers starts with $h_v^{(0)}=x_v$. For $1\le k\le K$ it updates all vertices
simultaneously:

$$
a_v^{(k)} = \mathrm{AGGREGATE}^{(k)}(\{\!\{ h_u^{(k-1)} : u \in N(v) \}\!\}), \qquad
h_v^{(k)} = \mathrm{COMBINE}^{(k)}(h_v^{(k-1)}, a_v^{(k)}).
$$

The graph embedding is $h_G = \mathrm{READOUT}(\{\!\{ h_v^{(K)} : v \in V(G) \}\!\})$,
where $V(G)$ is the vertex set of $G$. Both aggregating and reading out use multisets, so equal
features at distinct vertices contribute separate entries. An empty vertex set gives an empty multiset.

For one-dimensional Weisfeiler–Leman (1-WL) colour refinement, use the identity for aggregation and
readout. The combiner is an injective hash shared by both graphs. Here it retains its two inputs
as an ordered pair. Thus $c_v^{(0)}=x_v$ and

$$
c_v^{(k+1)} = (c_v^{(k)}, \{\!\{ c_u^{(k)} : u \in N(v) \}\!\}).
$$

At round $k\ge 0$, 1-WL **distinguishes** the graphs exactly when their readouts, the multisets of
vertex colours at that round, differ. At round zero this compares the initial feature multisets.

## Sources

- How Powerful are Graph Neural Networks? (Xu, Hu, Leskovec, Jegelka, ICLR 2019; arXiv:1810.00826) — arXiv / ICLR 2019, Sec 2 (eqs. 2.1-2.4), Sec 3 (WL test). <https://arxiv.org/pdf/1810.00826>

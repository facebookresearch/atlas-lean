# Channel dependency graph of a routing function

The channel dependency graph of a routing function has the network's channels as vertices and an edge from one channel to another whenever the routing function can send a message from the first directly onto the second.

**Interconnection network.** An *interconnection network* is a finite strongly connected directed graph $I = G(N, C)$: the vertices $N$ are processing nodes and the edges $C$ are unidirectional communication channels. Each channel $c_i$ has a source node $s_i$, a destination node $d_i$, and a queue of capacity $\mathrm{cap}(c_i) \ge 1$ flits (flow-control digits, the smallest unit a queue or channel can accept or refuse).

**Routing function.** A *routing function* is a map $R : C \times N \to C$ with $R(c_c, n_d) = c_n$ the next channel on the route from the current channel $c_c$ to the destination node $n_d$; a channel may not route to itself, $R(c, n) \neq c$. The routing is memoryless beyond the current channel: a message in $c_c$ carries no record of the route that brought it there, but $R$ depends on the current channel rather than only on the current node, which is what allows channels to be split.

**Channel dependency graph.** The *channel dependency graph* of $I$ and $R$ is the directed graph $D = G(C, E)$ with

$$E = \{(c_i, c_j) : R(c_i, n) = c_j \text{ for some } n \in N\}.$$

Since $R(c,n) \neq c$, $D$ has no loops (1-cycles).

**Virtual channels.** A physical channel may be split into a group of *virtual channels* that share its wires but each have their own queue; in this definition each virtual channel is a separate element of $C$, so splitting channels changes $D$.

*Example.* In a unidirectional ring of four nodes $n_0,\dots,n_3$ with channels $c_i$ from $n_i$ to $n_{i-1 \bmod 4}$ and routing in the only available direction, $D$ is the 4-cycle $c_3 \to c_2 \to c_1 \to c_0 \to c_3$. Splitting each $c_i$ into a high channel $c_{1i}$ and a low channel $c_{0i}$, and routing on high channels while the current node number is below the destination and on low channels otherwise, leaves $D$ acyclic, since every route visits channels in decreasing order $c_{13} > c_{12} > c_{11} > c_{10} > c_{03} > c_{02} > c_{01}$ ($c_{00}$ is unused).

*Boundaries.* The definition is for deterministic (oblivious) routing: one next channel per pair. Adaptive routing, which offers several next channels, needs a relation instead of a function, and acyclicity of its full dependency graph is no longer necessary for deadlock freedom (see west-first routing is deadlock free).

## Depends on

None.

## Proof depends on

None.

## Sources

- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939), Section II, Definitions 1–3 and the summary of notation (pp. 547–548); Section III and Fig. 2 (the four-node ring split into high and low virtual channels, p. 548–549).

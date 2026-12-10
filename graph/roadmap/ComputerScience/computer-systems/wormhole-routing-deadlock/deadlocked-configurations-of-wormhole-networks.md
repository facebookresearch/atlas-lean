# Deadlocked configurations of wormhole networks

A configuration of channel queues is deadlocked when no flit is about to arrive and every queue's head flit waits for a full queue; a routing function is deadlock free when no such configuration exists.

**Model.** Messages move through an interconnection network with routing function $R$ under the assumptions (i) a message arriving at its destination node is eventually consumed; (ii) a node can generate messages destined for any other node; (iii) the route of a message is determined only by its destination, not by other traffic (deterministic routing); (iv) messages may be of arbitrary length, generally longer than one flit; (v) once a queue accepts the first flit of a message it must accept the rest of that message before accepting flits of another (wormhole flow control); (vi) an available queue may arbitrate between messages requesting it but may not choose among waiting messages; (vii) nodes may produce messages at any rate subject to available queue space.

**Configurations.** A *configuration* assigns to each channel queue a list of flits, each destined for some node. Write $\mathrm{size}(c_i)$ for the number of flits in the queue of $c_i$ and, when it is nonempty, $\mathrm{head}(c_i)$ for the destination node of its first flit. A configuration is *legal* if

1. $\mathrm{size}(c_i) \le \mathrm{cap}(c_i)$ for every $c_i \in C$, and
2. it is *route-consistent*: every flit in the queue of a channel $c_i$ is destined for a node $n$ such that $c_i$ lies on the route of a message to $n$.

Route consistency is the condition that each message occupies only channels the routing permits it to use. It guarantees that for a nonempty queue with $\mathrm{head}(c_i) \neq d_i$, the channel $R(c_i, \mathrm{head}(c_i))$ is the next channel on the head flit's route, so that it is an edge of the channel dependency graph. Dally and Seitz's Definition 4 requires only the capacity bound; without route consistency, on a network with at least two nodes, filling every queue with flits not destined for its end node would satisfy the deadlock condition below for every routing function, so no routing function would be deadlock free.

**Deadlock.** A *deadlocked configuration* for $R$ is a nonempty legal configuration in which, for every channel $c_i$ with a nonempty queue,

$$\mathrm{head}(c_i) \neq d_i \quad\text{and}\quad \mathrm{size}\big(R(c_i, \mathrm{head}(c_i))\big) = \mathrm{cap}\big(R(c_i, \mathrm{head}(c_i))\big):$$

no flit is one step from its destination, and no head flit can advance because the queue of the next channel on its route is full. $R$ is *deadlock free* on $I$ if no deadlocked configuration exists.

*Example.* In the unidirectional four-node ring with one queue per channel, $c_i$ from $n_i$ to $n_{i-1 \bmod 4}$, filling the queue of each $c_i$ with flits destined for $n_{i-2 \bmod 4}$, two channels ahead, gives a deadlocked configuration. It is route-consistent, since the route from $n_i$ to $n_{i-2}$ is $c_i, c_{i-1}$. Every head flit needs the next channel $c_{i-1}$, whose queue is full.

*Boundaries.* Deadlock is defined as the existence of a legal configuration with this property, not as reachability of one from an empty network under some traffic; a legal configuration need not be reachable. The definition concerns deadlock only; livelock and starvation (a message overtaken forever) are different properties. Under virtual cut-through, which removes blocked messages from the network into node buffers, deadlock behaves as for store-and-forward routing, not as here.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)

## Proof depends on

None.

## Sources

- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939); open copy of the same text as Caltech Computer Science technical report 5231:TR:86 in the CaltechAUTHORS repository, doi:[10.7907/fd0yr-br438](https://doi.org/10.7907/fd0yr-br438), file <https://authors.library.caltech.edu/records/fd0yr-br438/files/5231-TR-86.pdf>. Section II, assumptions 1)–7) and Definitions 4–5 (journal p. 548; report pp. 2–4), including the reading "no flit is one step from its destination and no flit can advance because the queue for the next channel is full"; Section I and Fig. 1 on wormhole routing, the filled four-cycle and virtual cut-through (journal p. 547; report pp. 1–2).
- L. Schwiebert and D. N. Jayasimha, "A necessary and sufficient condition for deadlock-free wormhole routing", *Journal of Parallel and Distributed Computing* 32(1) (1996), 103–117, doi:[10.1006/jpdc.1996.0008](https://doi.org/10.1006/jpdc.1996.0008); open author's manuscript dated 2 July 1995 on the first author's site (page and definition numbers as there): <https://loren.eng.wayne.edu/papers/jpdc96.pdf>. Section 3, Definitions 11–12 (pp. 6–7): a configuration is legal if, among other conditions, "each message occupies only channels the routing algorithm permits the message to use" and capacities are not exceeded; the remark in Section 5 (p. 8) that a legal configuration need not be reachable.

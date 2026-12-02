# Deadlocked configurations of wormhole networks

A configuration of channel queues is deadlocked when no flit is about to arrive and every queue's head flit waits for a full queue; a routing function is deadlock free when no such configuration exists.

**Model.** Messages move through an interconnection network with routing function $R$ under the assumptions (i) a message arriving at its destination node is eventually consumed; (ii) a node can generate messages destined for any other node; (iii) the route of a message is determined only by its destination, not by other traffic (deterministic routing); (iv) messages may be of arbitrary length, generally longer than one flit; (v) once a queue accepts the first flit of a message it must accept the rest of that message before accepting flits of another (wormhole flow control); (vi) an available queue may arbitrate between messages requesting it but may not choose among waiting messages; (vii) nodes may produce messages at any rate subject to available queue space.

**Configurations.** A *configuration* assigns to each channel queue a list of flits, each destined for some node. Write $\mathrm{size}(c_i)$ for the number of flits in the queue of $c_i$ and, when it is nonempty, $\mathrm{head}(c_i)$ for the destination node of its first flit. A configuration is *legal* if $\mathrm{size}(c_i) \le \mathrm{cap}(c_i)$ for every $c_i \in C$.

**Deadlock.** A *deadlocked configuration* for $R$ is a nonempty legal configuration in which, for every channel $c_i$ with a nonempty queue,

$$\mathrm{head}(c_i) \neq d_i \quad\text{and}\quad \mathrm{size}\big(R(c_i, \mathrm{head}(c_i))\big) = \mathrm{cap}\big(R(c_i, \mathrm{head}(c_i))\big):$$

no flit is one step from its destination, and no head flit can advance because the queue of the next channel on its route is full. $R$ is *deadlock free* on $I$ if no deadlocked configuration exists.

*Example.* In the unidirectional four-node ring with one queue per channel and routing in the only direction, filling each channel's queue with flits destined for the node two channels ahead gives a deadlocked configuration: every head flit needs the next channel, whose queue is full.

*Boundaries.* Deadlock is defined as the existence of a legal configuration with this property, not as reachability of one from an empty network under some traffic; for formal treatments based on reachable states the two notions must be related separately. The definition concerns deadlock only; livelock and starvation (a message overtaken forever) are different properties. Under virtual cut-through, which removes blocked messages from the network into node buffers, deadlock behaves as for store-and-forward routing, not as here.

## Depends on

- [Channel dependency graph of a routing function](channel-dependency-graph-of-a-routing-function.md)

## Proof depends on

None.

## Sources

- W. J. Dally and C. L. Seitz, "Deadlock-free message routing in multiprocessor interconnection networks", *IEEE Transactions on Computers* C-36(5) (May 1987), 547–553, doi:[10.1109/TC.1987.1676939](https://doi.org/10.1109/TC.1987.1676939), Section II, assumptions 1)–7) and Definitions 4–5 (p. 548), including the reading "no flit is one step from its destination and no flit can advance because the queue for the next channel is full"; Section I on virtual cut-through versus wormhole routing (p. 547).
- F. Verbeek and J. Schmaltz, "Proof pearl: a formal proof of Dally and Seitz' necessary and sufficient condition for deadlock-free routing in interconnection networks", *Journal of Automated Reasoning* 48(4) (2012), 419–439, abstract: their formal condition differs slightly from Dally and Seitz's, from which the original can be derived.

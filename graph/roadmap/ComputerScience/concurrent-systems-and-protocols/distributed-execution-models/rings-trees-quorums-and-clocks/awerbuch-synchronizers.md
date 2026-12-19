# Awerbuch's synchronizer γ and the synchronization time–communication trade-off

Synchronous network algorithms can be run on fault-free asynchronous networks by a synchronizer; Awerbuch's synchronizer γ, for any 2 ≤ k < |V|, adds O(k|V|) messages and O(log_k |V|) time per pulse, and for every integer i ≥ 2 some networks force any synchronizer with per-pulse time below i − 1 to use more than |V|^{1+1/i}/4 messages per pulse.

**Theorem (Awerbuch, 1985).** Let $(V, E)$ be a connected undirected communication network of processors with distinct identities and no failures. In the *asynchronous* network every message, of bounded length, sent to a neighbour arrives after a finite but unpredictable delay; for measuring time, delays are assumed to be at most one unit. In the *synchronous* network, messages are sent only at the integer pulses of a global clock, at most one per link per pulse, and arrive within one unit. A *synchronizer* $\nu$ generates pulses at every node of the asynchronous network so that a node generates a new pulse only after it has received all messages of the synchronous algorithm sent to it by its neighbours at previous pulses; it must satisfy *safety* (a node generates pulse $p + 1$ only after it has received every message of the synchronous algorithm sent to it at pulse $p$) and *progress* (every node generates infinitely many pulses, each within bounded time when delays are at most one unit). $C(\nu)$ and $T(\nu)$ denote the communication (number of messages, acknowledgments of algorithm messages included) and time it adds per pulse, and $C_{\mathrm{init}}(\nu)$, $T_{\mathrm{init}}(\nu)$ the costs of its initialization. Running a synchronous algorithm $S$ with complexities $C_S, T_S$ under $\nu$ gives an asynchronous algorithm with

$$
C_A = C_S + T_S \cdot C(\nu) + C_{\mathrm{init}}(\nu), \qquad T_A = T_S \cdot T(\nu) + T_{\mathrm{init}}(\nu).
$$

Then:

1. synchronizer $\alpha$ has $C(\alpha) = O(|E|)$ and $T(\alpha) = O(1)$, and synchronizer $\beta$, after choosing a leader and a spanning tree, has $C(\beta) = O(|V|)$ and $T(\beta) = O(|V|)$;
2. for every parameter $k$ with $2 \le k < |V|$, synchronizer $\gamma$, run on a partition of $V$ into clusters with intra-cluster trees of height at most $\log_2 |V| / \log_2 k$ and fewer than $k|V|$ tree and preferred inter-cluster links, has $C(\gamma) = O(k|V|)$ and $T(\gamma) = O(\log_k |V|)$, with initialization costs $C_{\mathrm{init}}(\gamma) = O(k|V|^2)$ and $T_{\mathrm{init}}(\gamma) = O(|V| \log_2 |V| / \log_2 k)$;
3. for every integer $i \ge 2$ there are infinitely many networks, of girth at least $i$ and with more than $\tfrac14 |V|^{1 + 1/i}$ edges, in which every synchronizer $\delta$ with $T(\delta) < i - 1$ has $C(\delta) > \tfrac14 |V|^{1 + 1/i}$.

Choosing $k = |V|^{1/i}$ in item 2 gives time $O(i)$ and communication $O(|V|^{1 + 1/i})$, so items 2 and 3 show that the trade-off of synchronizer $\gamma$ is comparable to the best possible in the following sense only: time of order $i$ with communication $|V|^{1 + 1/i}$ is achievable, and time below $i - 1$ forces communication above $\tfrac14 |V|^{1 + 1/i}$. This is not optimality up to a constant factor, since rescaling the time by a constant changes the exponent $1/i$ and hence changes the communication by a factor polynomial in $|V|$.

## Expansion

A node is *safe* for a pulse once all messages it sent at that pulse have been acknowledged; a new pulse may be generated at a node once all its neighbours are known to be safe. Synchronizer $\alpha$ has every safe node tell its neighbours; synchronizer $\beta$ convergecasts safety to a leader along a spanning tree and broadcasts the next pulse. Synchronizer $\gamma$ partitions the network into clusters, runs $\beta$ inside each cluster along its intra-cluster tree, and $\alpha$ between neighbouring clusters along one preferred link per pair; its per-pulse costs are $O(|E_P|)$ messages and $O(H_P)$ time, where $E_P$ is the set of tree and preferred links and $H_P$ the maximum tree height. The partition is built cluster by cluster by breadth-first layers, stopping when a new layer has fewer than $k - 1$ times as many nodes as the cluster so far; each added layer multiplies the cluster size by at least $k$, which bounds $H_P$, and charging preferred links to the earlier cluster's rejected layer bounds $|E_P|$.

The lower bound uses graphs of girth at least $i$ with more than $\tfrac14 |V|^{1 + 1/i}$ edges: between pulses, information must flow between the endpoints of every edge, so either control messages use every edge, or some edge is unused and the information between its endpoints travels along a path of length at least $i - 1$, forcing $T(\delta) \ge i - 1$.

Key unstated prerequisites needed before this node is ready for formalization:

- The asynchronous and synchronous network models, with messages of bounded length and the unit-delay convention for time complexity.
- The formal correctness condition of a synchronizer, and a simulation theorem: the synchronized asynchronous execution reproduces the synchronous execution.
- Breadth-first-search clustering and the bounds on $H_P$ and $|E_P|$ of the partition algorithm.
- Existence of graphs with girth at least $i$ and more than $\tfrac14 |V|^{1 + 1/i}$ edges.
- A rigorous formulation of the information-flow argument behind the time lower bound.

## Depends on

- [Asynchronous message-passing systems](../asynchronous-message-passing-systems.md)
- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Proof depends on

- [Asynchronous message-passing systems](../asynchronous-message-passing-systems.md)
- [The CONGEST model of distributed computing](../../local-distributed-algorithms/deterministic-network-decomposition/the-congest-model.md)

## Sources

- Baruch Awerbuch, "Complexity of network synchronization", *Journal of the ACM* 32(4), 1985, 804–823, [https://doi.org/10.1145/4221.4227](https://doi.org/10.1145/4221.4227) (synchronizers α, β, γ and the lower bound).
- Baruch Awerbuch, "Complexity of Network Synchronization", MIT Laboratory for Computer Science Technical Memo MIT/LCS/TM-268, January 1985, [https://hdl.handle.net/1721.1/149078](https://hdl.handle.net/1721.1/149078) (Section 2 for the model and the complexity relations; Section 3.1 for synchronizers α, β, γ and their costs; Theorem 1 in Section 4 for the partition; Theorem 2 in Section 5 for the lower bound; numbering of this version).

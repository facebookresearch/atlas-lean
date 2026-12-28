# Leighton–Maggs–Rao theorem: O(congestion + dilation) packet routing schedules

Given any collection of packet paths in an arbitrary network with maximum edge congestion $c$ and maximum path length (dilation) $d$, there exists a synchronous packet-routing schedule delivering all packets in optimal time $O(c + d)$ with constant-size edge buffers.

**Theorem (Leighton, Maggs, and Rao, 1988/1994).** Let $G = (V, E)$ be a network and let $\mathcal{P} = \{P_1, \dots, P_N\}$ be a collection of simple directed paths (one per packet) with maximum edge congestion $c = \max_{e \in E} |\{i : e \in P_i\}|$ and maximum dilation $d = \max_i |P_i|$. Then there exists a synchronous store-and-forward routing schedule (at most one packet traversing each directed edge per time step) delivering every packet along its assigned path $P_i$ in total time

$$
O(c + d)
$$

using constant-size ($O(1)$) queues at every edge.

## Depends on

- [Directed path](../graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/is-path.md)

## Proof depends on

- [Lovász local lemma, general form](../../Combinatorics/probabilistic-combinatorics/lovasz-local-lemma-general-finite.md)
- [Multiplicative Chernoff bounds for independent [0,1]-valued scores](../../Probability/concentration-inequalities/chernoff-and-bernoulli-comparison-bounds/multiplicative-chernoff-bounds.md)

## Expansion

Formalize synchronous store-and-forward packet routing schedules, edge congestion $c$, and dilation $d$. Prove the Leighton–Maggs–Rao recursive delay-refinement theorem via the Lovász Local Lemma: (1) assign each packet $i$ an initial random delay $\delta_i \in [0, \alpha c]$ so that in every time frame of length $T = \Theta(\log(c + d))$, the number of packets crossing any edge $e$ is bounded by $O(T)$ with bad-event dependency degree $\mathrm{poly}(c, d)$, whence the Lovász Local Lemma guarantees a good delay assignment; (2) recursively refine delays inside each frame down to frames of length $O(\log\log(c+d))$, and finally $O(1)$, yielding an edge-conflict-free schedule of total length $O(c + d)$ and $O(1)$ queue capacity per edge.

## Sources

- F. T. Leighton, B. M. Maggs, and S. B. Rao, "Packet routing and job-shop scheduling in $O(\text{congestion} + \text{dilation})$ steps", *Combinatorica* 14(2) (1994), 167–186 (conference version: *FOCS 1988*, 256–269).

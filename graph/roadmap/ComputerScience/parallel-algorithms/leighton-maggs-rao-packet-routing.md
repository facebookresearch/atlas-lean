# Leighton–Maggs–Rao packet routing theorem: O(C + D) schedules with constant buffers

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

Formalize synchronous edge-capacitated packet schedules, congestion $C$, dilation $D$, and frame-based schedule refinement. Prove the Leighton–Maggs–Rao theorem via iterated application of the Lovász Local Lemma: (1) assign each packet an initial random start delay in $\{0, \dots, \alpha C\}$ so that in every time frame of length $T_1 = \log(C+D)$, at most $O(T_1)$ packets cross any edge (proving existence of a good delay vector by LLL since edge-frame bad events depend only on packets sharing edges); (2) recursively refine frames of length $T_i$ down to $T_{i+1} = \log T_i$ by adding local random delays within each frame, bounding both congestion per frame and total schedule expansion by a geometric series summing to $O(C + D)$; and (3) resolve the final $O(1)$-size frames directly with $O(1)$ edge queues.

## Sources

- F. T. Leighton, B. M. Maggs, and S. B. Rao, "Packet routing and job-shop scheduling in $O(\text{congestion} + \text{dilation})$ steps", *Combinatorica* 14(2) (1994), 167–186 (conference version: *FOCS 1988*, 256–269).

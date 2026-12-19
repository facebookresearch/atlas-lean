# Maximal fractional matching needs $\Omega(\Delta)$ rounds in the LOCAL model

Every deterministic LOCAL algorithm that finds a maximal fractional matching on graphs of maximum degree Δ in a number of rounds depending only on Δ needs Ω(Δ) rounds, so the known O(Δ)-round algorithm is optimal; this was the first linear-in-Δ lower bound for a natural graph problem in the LOCAL model.

**Theorem (Göös, Hirvonen and Suomela, 2015).** Let $G = (V, E)$ be a finite simple graph. A *fractional matching* is a map $y : E \to [0, 1]$ with $y[v] = \sum_{e \ni v} y(e) \le 1$ for every $v \in V$; a node $v$ is *saturated* if $y[v] = 1$, and $y$ is *maximal* if every edge has at least one saturated endpoint. Consider deterministic algorithms in the LOCAL model, where nodes have unique identifiers from $\mathbb N$, messages and local computation are unbounded, and every node finally outputs a value for each of its incident edges; the output defines $y$ only if the two endpoints of every edge output the same value, which is part of the correctness requirement. Let $A$ be such an algorithm that, on every graph of maximum degree at most $\Delta$, outputs a maximal fractional matching within $t(\Delta)$ rounds, where $t$ depends only on $\Delta$ and not on the number of nodes. Then $t(\Delta) = \Omega(\Delta)$; that is, no deterministic LOCAL algorithm finds a maximal fractional matching in $o(\Delta)$ rounds. The source also extends the bound to randomized algorithms by a local derandomization argument with its own hypotheses on the number of nodes, the identifier range and the success probability; that extension is not part of this statement.

## Expansion

The proof first works in the weak edge-colouring model EC, where a proper edge colouring with $O(\Delta)$ colours is given and there are no identifiers, on loopy edge-coloured multigraphs, in which every node has a loop. On a loopy graph every EC-algorithm for the problem must saturate all nodes, and an unfold-and-mix argument on a sequence of loopy graphs shows that the problem needs $\Omega(\Delta)$ rounds there. Second, a chain of simulations EC to PO (port numbering and orientation) to OI (order-invariant algorithms) to ID (unique identifiers) shows that a $t$-round ID-algorithm for maximal fractional matchings on graphs of maximum degree $\Delta$ yields a $t$-round EC-algorithm on loopy graphs of maximum degree $\Delta/2$: the OI step uses Ramsey's theorem in the manner of Naor and Stockmeyer, and the PO step runs the order-invariant algorithm on a canonically ordered universal cover. Combining the steps gives $t = \Omega(\Delta)$.

For randomized algorithms the source adapts the Naor–Stockmeyer argument: for every $n$ there is a set of $n$ identifiers and an assignment of random strings to them on which the algorithm is correct on all graphs with those identifiers, and the Ramsey step is redone with finite Ramsey's theorem.

Key unstated prerequisites needed before this node is ready for formalization:

- The EC, PO, OI and ID models on multigraphs with loops, and lifts and universal covers of port-numbered graphs on which anonymous algorithms behave identically.
- The loopiness lemma: on a loopy EC-graph, every EC-algorithm computing a maximal fractional matching saturates every node.
- Infinite and finite Ramsey's theorem in the form used by Naor and Stockmeyer to make an algorithm order-invariant on a large identifier set.
- The derandomization lemma of Naor and Stockmeyer for algorithms whose running time depends only on $\Delta$.

## Depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Fractional matchings and the fractional matching number](../../../graph-algorithms/spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/dynamic-matching-against-adaptive-adversaries/fractional-matching-number.md)

## Proof depends on

- [The LOCAL model](../../distributed-execution-models/the-local-model.md)
- [Fractional matchings and the fractional matching number](../../../graph-algorithms/spanning-trees-flows-matchings/almost-linear-flows-cuts-and-dynamic-matching/dynamic-matching-against-adaptive-adversaries/fractional-matching-number.md)
- [Covering maps preserve LOCAL executions; no anonymous leader election](../local-model-symmetry-and-lcl/covering-maps-preserve-local-executions-no-anonymous-leader-election.md)

## Sources

- Mika Göös, Juho Hirvonen and Jukka Suomela, "Linear-in-$\Delta$ lower bounds in the LOCAL model", *Distributed Computing* 30(5), 2015, 325–338, [https://doi.org/10.1007/s00446-015-0245-8](https://doi.org/10.1007/s00446-015-0245-8) (main theorem).
- Mika Göös, Juho Hirvonen and Jukka Suomela, "Linear-in-$\Delta$ Lower Bounds in the LOCAL Model", arXiv version, [https://arxiv.org/abs/1304.1007v1](https://arxiv.org/abs/1304.1007v1) (Theorem 1 with Sections 1.2–1.4 for the definitions and model; Section 2 for the proof outline; Section 5.5 for the final argument; Appendix B for randomized algorithms).

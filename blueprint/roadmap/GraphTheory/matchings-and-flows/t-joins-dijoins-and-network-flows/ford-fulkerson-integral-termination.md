# Ford–Fulkerson terminates on integral capacities

Let $N = (V, A, c, s, t)$ be a finite capacitated directed network with $n = |V| \ge 2$, $m = |A| \ge 1$, $s \ne t$, and integral arc capacities $c : A \to \mathbb{Z}_{\ge 0}$. Let $F^*$ be the value of a maximum flow. Starting from the zero flow, the Ford–Fulkerson method, which augments along any residual $s$–$t$ path by its bottleneck residual capacity, terminates after at most $F^*$ augmentations, with an integral maximum flow.

## Proof idea

Every intermediate flow is integral, so every bottleneck residual capacity is a positive integer and each augmentation raises the flow value by at least $1$. The value never exceeds $F^*$, so there are at most $F^*$ augmentations, and at termination no residual $s$–$t$ path exists, so the flow is maximum by the max-flow min-cut theorem.

## Remarks

That a maximum flow can be taken integral is the [Integral flow theorem](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/exists-nat-max-flow.md). For shortest augmenting paths the number of augmentations is bounded independently of the capacities, by the [Edmonds–Karp augmentation bound](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/four-mul-le-of-reachable.md) and [Edmonds–Karp terminates within $(n^3 - n)/4$ augmentations](../../../ComputerScience/graph-algorithms/spanning-trees-flows-matchings/edmonds-karp-algorithm/exists-not-reachable-iterate-step.md).

## Expansion

Statement prerequisites:

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)

Proof prerequisites:

- [Max-flow min-cut theorem](../max-flow-min-cut-theorem/max-flow-min-cut.md)

## Sources

- L. R. Ford Jr. and D. R. Fulkerson, *Flows in Networks*, Princeton University Press, 1962, Ch. I, §5–8, <https://doi.org/10.1515/9781400875184>

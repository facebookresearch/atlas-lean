# Cyclicity of a live and bounded free-choice net is equivalent to marking every trap

Let $(N,M_0)$ be a [live](../../liveness-and-deadlock-freedom.md) and [bounded](../../boundedness-and-safeness.md) net that is [extended free-choice](../extended-free-choice-nets.md), whose net is connected and has at least one place and one transition. The net $(N,M_0)$ is [cyclic](home-markings-and-cyclic-petri-nets.md) if and only if its initial marking $M_0$ marks every [trap](../../siphons-and-traps.md) of $N$.

The book calls a nonempty trap *proper*. Traps on this graph are nonempty by definition, so the two formulations coincide. Connectedness is necessary: take places $p$ and $s$ and one transition $t$ with arcs $p\to t\to p$, and mark only $p$. The resulting disconnected net is live, bounded and cyclic, but leaves the trap $\{s\}$ unmarked.

## Depends on

- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [Home Marking Theorem for live and bounded free-choice nets](home-marking-theorem-for-live-bounded-free-choice-nets.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), the cyclic-net definition, printed pp. 8–9, and Theorem 8.11 with proof, printed pp. 182–183. The disconnected example is a direct check included here to delimit the source's connected net-system convention.

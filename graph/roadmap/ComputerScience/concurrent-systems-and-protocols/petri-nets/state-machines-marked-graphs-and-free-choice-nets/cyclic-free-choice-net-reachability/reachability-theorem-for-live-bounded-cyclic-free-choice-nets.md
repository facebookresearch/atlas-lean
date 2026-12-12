# Reachability theorem for live, bounded and cyclic free-choice nets

Let $(N,M_0)$ be a [live](../../liveness-and-deadlock-freedom.md), [bounded](../../boundedness-and-safeness.md) and [cyclic](home-markings-and-cyclic-petri-nets.md) net that is [extended free-choice](../extended-free-choice-nets.md), whose net is connected and has at least one place and one transition. A marking $M$ is reachable from $M_0$ if and only if both of the following hold:

1. $M$ and $M_0$ [agree on all S-invariants](../../invariants-siphons-and-traps/agreement-on-all-s-invariants.md).
2. $M$ marks every [trap](../../siphons-and-traps.md) of $N$.

The book calls a nonempty trap *proper*. Traps on this graph are nonempty by definition, so the two formulations coincide.

## Depends on

- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Agreement of markings on all S-invariants](../../invariants-siphons-and-traps/agreement-on-all-s-invariants.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [Home Marking Theorem for live and bounded free-choice nets](home-marking-theorem-for-live-bounded-free-choice-nets.md)
- [Second Confluence Theorem for free-choice nets](second-confluence-theorem-for-free-choice-nets.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Theorem 9.6 (Reachability Theorem) and proof, printed p. 194.

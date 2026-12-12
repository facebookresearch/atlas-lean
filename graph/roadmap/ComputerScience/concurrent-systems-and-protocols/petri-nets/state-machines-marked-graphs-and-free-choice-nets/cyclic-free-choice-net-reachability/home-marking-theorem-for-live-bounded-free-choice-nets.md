# Home Marking Theorem for live and bounded free-choice nets

Let $(N,M_0)$ be a [live](../../liveness-and-deadlock-freedom.md) and [bounded](../../boundedness-and-safeness.md) net that is [extended free-choice](../extended-free-choice-nets.md), whose net is connected and has at least one place and one transition. A marking $H$ reachable from $M_0$ is a [home marking](home-markings-and-cyclic-petri-nets.md) if and only if $H$ marks every [trap](../../siphons-and-traps.md) of $N$.

The book calls a nonempty trap *proper*. Traps on this graph are nonempty by definition, so the two formulations coincide.

## Depends on

- [Home markings and cyclic Petri nets](home-markings-and-cyclic-petri-nets.md)
- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)

## Proof depends on

- [First Confluence Theorem for free-choice nets](first-confluence-theorem-for-free-choice-nets.md)
- [Marked traps stay marked](../../invariants-siphons-and-traps/marked-traps-stay-marked.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Theorem 8.11 (Home Marking Theorem) and proof, printed pp. 182–183; Proposition 8.6, printed pp. 174–175, proves the necessary direction.

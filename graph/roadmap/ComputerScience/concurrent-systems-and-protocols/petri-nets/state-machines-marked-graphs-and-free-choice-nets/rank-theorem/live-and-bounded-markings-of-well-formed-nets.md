# Live and bounded free-choice nets are the well-formed nets with every siphon marked

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) whose net is [connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition, and let $M_0$ be a marking of $N$. Then $(N, M_0)$ is [live](../../liveness-and-deadlock-freedom.md) and [bounded](../../boundedness-and-safeness.md) if and only if $N$ is [well formed](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md) and $M_0$ marks every [siphon](../../siphons-and-traps.md) of $N$, that is, puts a token on some place of it.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Siphons and traps](../../siphons-and-traps.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)

## Proof depends on

- [Minimal siphons of a well-formed free-choice net are traps](minimal-siphons-of-well-formed-nets-are-traps.md)
- [Live free-choice nets have the siphon–trap property](../live-free-choice-nets-have-the-siphon-trap-property.md)
- [The siphon–trap property implies liveness for extended free-choice nets](../liveness-from-the-siphon-trap-property/siphon-trap-sufficiency.md)
- [A connected live bounded net is strongly connected](../s-component-bounds/strong-connectivity-of-live-bounded-nets.md)
- [S-components cover the places of a live bounded extended free-choice net](../s-component-bounds/s-coverability-of-live-bounded-nets.md)
- [An S-component cover bounds every marking of a strongly connected extended free-choice net](../s-component-bounds/boundedness-from-an-s-component-cover.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Theorem 6.17 and its proof, printed p. 129.

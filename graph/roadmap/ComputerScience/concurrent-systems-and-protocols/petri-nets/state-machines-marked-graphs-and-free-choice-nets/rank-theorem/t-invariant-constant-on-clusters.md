# A positive T-invariant that is constant on clusters

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) whose net is [connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition. If $N$ is [well formed](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md), then $N$ has a T-invariant $J$ with $J(t) > 0$ for every transition $t$ and $J(t) = J(u)$ whenever the transitions $t$ and $u$ lie in the same [cluster](../clusters-of-a-net.md).

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [T-invariants and reproducing firing sequences](../../invariants-siphons-and-traps/t-invariants-and-reproducing-sequences.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)

## Proof depends on

- [S-components of a net](../s-components.md): every S-component of any net keeps its number of tokens, so a net whose places are covered by S-components is bounded
- [S-components cover the places of a live bounded extended free-choice net](../s-component-bounds/s-coverability-of-live-bounded-nets.md)
- [A connected live bounded net is strongly connected](../s-component-bounds/strong-connectivity-of-live-bounded-nets.md)
- [Boundedness and safeness of Petri nets](../../boundedness-and-safeness.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Definition 6.8, Proposition 6.9 and Lemma 6.10 with its proof, printed pp. 123–125. The proof adds to each cluster a circuit through its transitions, which makes them occur in turn, and reads $J$ off a repeated marking of the larger net.

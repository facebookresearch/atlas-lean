# Lower bound for the rank of a free-choice net that is not well formed

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) whose net is [connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition, and suppose that $N$ has a positive S-invariant and a positive T-invariant. If $N$ is not [well formed](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md), then the rank of the incidence matrix of $N$ is at least the number of [clusters](../clusters-of-a-net.md) of $N$.

Since a positive S-invariant bounds every marking, not being well formed means here that no marking of $N$ is live.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [Incidence matrix and marking equation of an ordinary net](../../invariants-siphons-and-traps/incidence-matrix-and-marking-equation-of-an-ordinary-net.md)
- [A positive S-invariant implies boundedness](../../invariants-siphons-and-traps/positive-s-invariant-implies-boundedness.md)
- [T-invariants and reproducing firing sequences](../../invariants-siphons-and-traps/t-invariants-and-reproducing-sequences.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)

## Proof depends on

- [Positive S- and T-invariants make a connected net strongly connected](positive-invariants-imply-strong-connectedness.md)
- [Linearly dependent allocated transitions carry a semi-positive T-invariant](linear-dependence-of-allocated-transitions.md)
- [Allocations pointing to a set of clusters](allocations-pointing-to-a-set-of-clusters.md)
- [Circuit-free allocations avoiding the maximal trap](../circuit-free-allocations-avoiding-the-maximal-trap.md)
- [The siphon–trap property implies liveness for extended free-choice nets](../liveness-from-the-siphon-trap-property/siphon-trap-sufficiency.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Section 6.2, Propositions 6.6 and 6.15, printed pp. 114–121 and 128.

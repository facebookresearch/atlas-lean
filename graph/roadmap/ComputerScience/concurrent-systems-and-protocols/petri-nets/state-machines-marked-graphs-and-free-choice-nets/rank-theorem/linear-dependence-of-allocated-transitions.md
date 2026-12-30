# Linearly dependent allocated transitions carry a semi-positive T-invariant

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) whose net is [connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition, and suppose that $N$ has a positive S-invariant and a positive T-invariant. Let $\alpha$ be an [allocation](../allocations-of-clusters.md) of a set $\mathcal{C}$ of clusters. Then at least one of the following holds:

- the columns of the incidence matrix of $N$ that belong to the allocated transitions $\alpha(c)$, $c \in \mathcal{C}$, are linearly independent over $\mathbb{Q}$;
- there is a T-invariant $J \ne 0$ with $J(t) \ge 0$ for every transition $t$ and $J(t) = 0$ for every transition $t$ that is not allocated.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [Allocations of clusters](../allocations-of-clusters.md)
- [Incidence matrix and marking equation of an ordinary net](../../invariants-siphons-and-traps/incidence-matrix-and-marking-equation-of-an-ordinary-net.md)
- [A positive S-invariant implies boundedness](../../invariants-siphons-and-traps/positive-s-invariant-implies-boundedness.md)
- [T-invariants and reproducing firing sequences](../../invariants-siphons-and-traps/t-invariants-and-reproducing-sequences.md)
- [Linearly independent family](../../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/bases/linear-independent.md)

## Proof depends on

None.

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Lemma 6.2 and its proof, printed pp. 115–116. The proof takes the positive part of an integer T-invariant supported on allocated transitions.

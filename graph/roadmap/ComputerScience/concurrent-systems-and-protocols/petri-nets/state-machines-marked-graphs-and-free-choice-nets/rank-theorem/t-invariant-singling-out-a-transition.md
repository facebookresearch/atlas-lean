# A positive T-invariant that singles out one transition of a cluster

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) whose net is [connected](../connected-and-strongly-connected-nets.md) and has at least one place and one transition. Suppose that $N$ is [well formed](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md) and let $t$ be a transition of $N$. Then $N$ has a T-invariant $J_t$, positive at every transition, such that

- $J_t(u) = J_t(v)$ for all transitions $u \ne t$ and $v \ne t$ in the same [cluster](../clusters-of-a-net.md);
- $J_t(t) > J_t(u)$ for every transition $u \ne t$ in the cluster of $t$.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Connected and strongly connected nets](../connected-and-strongly-connected-nets.md)
- [Clusters of a net](../clusters-of-a-net.md)
- [T-invariants and reproducing firing sequences](../../invariants-siphons-and-traps/t-invariants-and-reproducing-sequences.md)
- [Well-formed nets have a positive T-invariant](../../invariants-siphons-and-traps/well-formed-nets-have-a-positive-t-invariant.md)

## Proof depends on

- [A positive T-invariant that is constant on clusters](t-invariant-constant-on-clusters.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf>, Lemma 6.11 and its proof, printed pp. 125–126. The proof applies the preceding lemma to the net with a copy of $t$ added.

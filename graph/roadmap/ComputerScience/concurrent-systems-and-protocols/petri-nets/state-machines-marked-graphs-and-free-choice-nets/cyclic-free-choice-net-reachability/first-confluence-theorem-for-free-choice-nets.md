# First Confluence Theorem for free-choice nets

Let $N$ be an [extended free-choice net](../extended-free-choice-nets.md) with incidence matrix $\mathbf N$. Let $K$ and $L$ be markings such that both $(N,K)$ and $(N,L)$ are [live](../../liveness-and-deadlock-freedom.md). If

$$
L=K+\mathbf N X
$$

for some vector $X\in\mathbb N^T$, then $K$ and $L$ have a common successor: some marking is reachable from both.

## Depends on

- [Extended free-choice nets](../extended-free-choice-nets.md)
- [Liveness and deadlock-freedom of Petri nets](../../liveness-and-deadlock-freedom.md)
- [Incidence matrix and marking equation of an ordinary net](../../invariants-siphons-and-traps/incidence-matrix-and-marking-equation-of-an-ordinary-net.md)
- [Reachability set and reachability graph](../../reachability-set-and-reachability-graph.md)

## Proof depends on

- [The state equation](../../state-equation.md)
- [Runs compose by appending firing sequences](../../run-append.md)

## Sources

- J. Desel and J. Esparza, *Free Choice Petri Nets*, Cambridge Tracts in Theoretical Computer Science 40, Cambridge University Press, 1995, author's copy <https://www.model.in.tum.de/~esparza/fcbook-middle.pdf> (read 12 December 2026), Theorem 8.4 (First Confluence Theorem) and proof, printed pp. 171–173.

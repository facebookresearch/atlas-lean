# Finite computation tree of a terminating π-term

Let $P$ be a terminating plain π-term. For a term $R$, write $[R]$ for its
structural congruence class. Put an edge $[R]\to[S]$ when some representatives
reduce one to the other in a single step.

Form the rooted tree of all finite paths in this graph starting at $[P]$.
The root is the path of length zero. Each child extends its parent's path
by one edge to a successor class. Paths with different histories stay
distinct even when they end in the same class.

This tree is finite. Its height $h$, measured in edges, is the maximum
length of a reduction sequence from $P$. In particular $h=0$ if $P$ has
no successor.

## Depends on

- [Plain π-terms](term.md)
- [Reduction](reduces.md)
- [Structural congruence](cong.md)
- [Termination of a plain π-term](termination-of-plain-pi-terms.md)

## Proof depends on

- [Finite branching of plain π-reduction modulo structural congruence](finite-branching-of-plain-pi-reduction.md)
- [König's lemma for finitely branching graphs](../../concurrent-systems-and-protocols/petri-nets/decision-procedures/konig-s-lemma-for-finitely-branching-graphs.md)

## Expansion

Check projection of reductions and lifting of finite and infinite paths
from the specified representative $P$. Apply the finite branching argument
to the tree of paths, counting only reductions as steps.

## Sources

See the [congruence and quotient tree conventions](hierarchy-from-termination.md#sources).
The tree and height assertions are derived here.

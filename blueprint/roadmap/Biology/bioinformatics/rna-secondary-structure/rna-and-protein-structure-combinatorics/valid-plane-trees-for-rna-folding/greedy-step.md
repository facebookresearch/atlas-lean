# One step of the greedy algorithm

The state is a stack of positions, head first, with
the set of pairs recorded so far. Reading position `k`: if the stack has top `t` with
`P t = A.compl (P k)`, that is, the letter on top is the complement of `p_k`, then `t` is
popped and `(t, k)` is recorded; otherwise `k` is pushed, in particular when the stack is
empty.

## Sources

- F. Black, E. Drellich and J. Tymoczko, *Valid plane trees: combinatorial models for RNA secondary structures with Watson–Crick base pairs*, arXiv:1501.03238v2 (2017), Definition 3.2.

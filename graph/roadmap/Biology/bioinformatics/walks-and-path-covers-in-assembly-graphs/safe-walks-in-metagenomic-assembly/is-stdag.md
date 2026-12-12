# s–t DAGs

The arc network `tail head : E → V` is an `s`–`t` DAG when some rank
`r : V → ℕ` satisfies `r (tail e) < r (head e)` for every arc `e`, no arc enters `s`, no arc leaves
`t`, the tail of every arc is `s` or the head of some arc, and the head of every arc is `t` or the
tail of some arc.

Parallel arcs are allowed, and vertices on no arc are unconstrained.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Section 2, "Notation" (a DAG with a single source `s` and a single sink `t`).

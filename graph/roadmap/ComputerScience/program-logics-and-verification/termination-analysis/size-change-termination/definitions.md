# Definitions

The size-change notions for a program `P` and a value relation `r`, each fixed by its law:
`weak x y` holds exactly when `r x y` or `x = y`; `flow` holds the finite and infinite words of
calls in which each call's callee is the next call's caller and the first call, if any, is made
from function `0`, and `flowOmega` holds its infinite members; `safe c G` holds exactly when, for
every argument assignment `env` of the caller of `c` and every successful value `x` of the `j`-th
argument of `c`, an edge of `G` from `i` to `j` labelled `strict` gives `r x (env i)` and one
labelled `weak` gives `weak x (env i)`; `multipath graphs` replaces each call of a word by its
graph in `graphs`; `thread M start` holds of the nonempty words of parameters whose `n`-th letter
lies at position `start + n` of `M` and whose consecutive letters are joined by an edge of the
graph at that position; `descOmega graphs` holds the members of `flowOmega` whose multipath has an
infinite thread, starting at some position, with infinitely many `strict` edges; and
`sizeChangeTerminating graphs hsafe` holds exactly when `flowOmega = descOmega graphs`.

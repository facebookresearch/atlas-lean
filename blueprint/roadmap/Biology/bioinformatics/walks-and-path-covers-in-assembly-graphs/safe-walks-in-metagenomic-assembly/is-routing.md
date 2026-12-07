# Routings

A routing of `k` paths out of `{v | ord v < i}` is a map `g : Fin k → E` whose
values lie in `topCut tail head ord i` and which takes every arc of that cut as a value.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Definition 2 (a surjective map from `[k]` onto `A⁺(Sᵢ)`).

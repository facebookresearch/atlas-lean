# Extensions of routings

The map `g' : Fin k → E` extends `g : Fin k → E` at number `i`
when, for every `j`, `g' j = g j` if the tail of `g' j` is not numbered `i`, and the head of `g j`
is numbered `i` if the tail of `g' j` is numbered `i`.

For routings `g` out of `Sᵢ` and `g'` out of `S_{i+1}`, with `ord vⱼ = j - 1`, the added vertex
`v_{i+1}` is the one numbered `i`.

## Sources

- K. Kloster et al., *A practical fpt algorithm for Flow Decomposition and transcript assembly*, arXiv:1706.07851 (2017), Definition 2.

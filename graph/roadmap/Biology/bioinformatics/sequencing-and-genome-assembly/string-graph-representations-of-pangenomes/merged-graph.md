# Merged Graph

The **merged variation graph** of the strings `S` at `k`: its vertices are the classes
`MergedVertex S k`, each vertex `u` is labelled by the one-letter word `[mergedLetter S k u]`, and
it has an edge from the class of `(i, x)` to the class of `(i, x + 1)` for every string `S i` and
every `x` with `x + 1 < |S i|`.

# One update of the automaton

For a draw `d = (x, k, u, w, z)`: if `x` is empty, or
`emptyNeighbours L c x` is empty, the configuration is unchanged; otherwise, for the gland `g` at
`x`, the site `x` is emptied when `u < deathProb p g`, and else `x` receives
`daughter p n g 0 w z` and `chosenNeighbour L c x k` receives `daughter p n g 1 w z`.

## Sources

- A. Sottoriva et al., Nature Genetics 47 (2015), 209–216, Online Methods, "Computational framework", second and third paragraphs, doi:10.1038/ng.3214.

# Reduction of the arcs entering a read

`reduceArcs M red E` runs the reduction on the list
`E` of the arcs entering one read, all unprocessed at first, with at most `|E|` passes (enough under
the hypotheses of `reduceArcs_eq`), and returns the kept arcs and the number of passes.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (one iteration of the outer loop).

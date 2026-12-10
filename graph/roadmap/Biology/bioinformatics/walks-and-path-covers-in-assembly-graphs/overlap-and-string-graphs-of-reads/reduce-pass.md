# One pass of the reduction

`reducePass M red S C` scans the arc records `S` in order, each
with its processed flag, starting from the chunk `C` of kept arcs. An unprocessed arc `e` that some
kept arc `c` reduces (`red c e`) is marked processed; otherwise, if the chunk holds fewer than `M`
arcs, `e` joins it and is marked processed; otherwise `e` stays unprocessed. It returns the new
flags and the final chunk.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (the body of the while loop).

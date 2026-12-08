# Passes of the reduction

`reduceLoop M red n S` runs passes of `reducePass` from an empty
chunk while some arc is unprocessed, at most `n` times, and returns the kept arcs (the chunks in
order) and the number of passes.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, Algorithm 5 (the while loop).

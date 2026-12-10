# Records of the reduction at one read

Each pass of the reduction at a read with incoming arc
list `E` reads the `|E|` arc records and the `|E|` processed flags and writes the `|E|` flags, so
the reduction at that read reads or writes `3 |E|` records per pass.

## Sources

- P. Bonizzoni, G. Della Vedova, Y. Pirola, M. Previtali and R. Rizzi, "An External-Memory Algorithm for String Graph Construction", arXiv:1405.7520v2 (2015), Section 4, proof of Theorem 31.

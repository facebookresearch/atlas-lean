# Finite random-tape machines

A binary Turing machine with $s$ control states, one
read-only input tape, a write-only output, $k$ ordinary binary work tapes and a read-only random
tape. Tape number zero among the $k+1$ auxiliary tapes holds the random bits. Every table entry
forbids writes to that tape but may move its head. The table sees only the state and the symbols
under the heads.

## Sources

- R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010, §2.1.2, Definition 23.4 (a Turing machine equipped with an extra random tape); the tape layout is derived here.

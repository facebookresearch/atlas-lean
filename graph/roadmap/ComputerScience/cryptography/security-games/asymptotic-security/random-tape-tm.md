# Finite random-tape machines

A binary Turing machine with $s$ control states, one
read-only input tape, a write-only output, $k$ ordinary binary work tapes and a read-only random
tape. To initialise the configuration, `run` uses `loadTape` to put the random bits on tape zero
among the $k+1$ auxiliary tapes. Every table entry forbids writes to that tape but may move its
head. The table sees only the state and the symbols under the heads.

## Sources

- R. Pass and A. shelat, *A Course in Cryptography*, Cornell University, 2010, [§2.1.2, Definition 23.4, p. 23](https://www.cs.cornell.edu/courses/cs4830/2010fa/lecnotes.pdf) (a randomized algorithm as a machine with an additional tape of random bits); the tape layout is derived here.

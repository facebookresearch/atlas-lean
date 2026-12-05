# Is Alg Run

`ps` is the run of Algorithm 1 from `(g, h)` performing the operations coded by `ops`: it
starts at `(g, h)`, has one more pair than `ops` has codes, each pair is obtained from the
previous one by the step (`AlgStep`) coded by the corresponding element of `ops`, and in the last
pair the two genomes coincide, so the breakpoint graph has only balanced trivial cycles and both
loops of the algorithm have ended.

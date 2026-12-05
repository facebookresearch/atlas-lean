# Eager sampling with transcripts

Let `c` make at most `q` queries along every path, and
let the oracle answer each query `x` by `e x r` for a fresh uniform `r` in a finite nonempty
type. Post-processing the output and transcript of `c` under `evalLog` by `g` gives the same
distribution as running `withLog [] c` on a uniform tape `ρ : Fin q → Rnd` drawn up front, the
`i`-th query `x` being answered by `e x (ρ i)`, and applying `g` to its output. The default `d`
is the result if the tape runs out, which the query bound rules out.

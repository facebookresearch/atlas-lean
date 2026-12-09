# Score-ordering errors happen only when the generator is in the target database

For a
target database `S`, scores `BF : P → ℝ` and a generating peptide `p`, a score-ordering error
implies `inDatabase S p = true`, that is `H_g = 1`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (score-ordering errors need `T` to contain the true generator) and Section 3.1 (the score-ordering error rate `1 - P{G_g(P̂_g) | H_g = 1, S_g, t_g}`).

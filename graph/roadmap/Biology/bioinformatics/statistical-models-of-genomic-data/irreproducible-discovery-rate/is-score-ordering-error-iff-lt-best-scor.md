# Score-ordering errors are strict deficits from the best target score

For a nonempty
target database `S`, scores `BF : P → ℝ` and a generating peptide `p`, a score-ordering error
occurs iff `p ∈ S` and `BF p < bestScore S hS BF`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (score-ordering errors, with the inferred match `P̂ = argmax_{P ∈ T} Score(P, S)`) and Section 3.1.

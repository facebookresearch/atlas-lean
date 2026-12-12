# Score-ordering error

For a target database `S`, scores `BF : P → ℝ` of one spectrum and
the peptide `p` that generated it, `IsScoreOrderingError S BF p` holds when `p ∈ S` and some
peptide `p' ∈ S` has `BF p < BF p'`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Section 1 (the inferred match `P̂` is wrong although `T` contains the true generator `P*`, because `Score(P̂, S) > Score(P*, S)`) and Section 3.1 (the score-ordering error rate).

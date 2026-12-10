# Best database score of a spectrum

For a nonempty finite peptide database `S` and scores
`BF : P → ℝ` of one spectrum against the peptides, `bestScore S hS BF = max_{p ∈ S} BF p`, the
`Finset.sup'` of `BF` over `S`.

## Sources

- C. McKennan, Z. Sang and Y. Shi, *A novel framework to quantify uncertainty in peptide-tandem mass spectrum matches with application to nanobody peptide identification*, Ann. Appl. Stat. 19 (2025), 614–636; numbering as in arXiv:2110.07818v1: Proposition 3.1 (the target and decoy scores `z_g^(T) = max_{P ∈ T} BF_g(P)` and `z_g^(D) = max_{P ∈ D} BF_g(P)`).

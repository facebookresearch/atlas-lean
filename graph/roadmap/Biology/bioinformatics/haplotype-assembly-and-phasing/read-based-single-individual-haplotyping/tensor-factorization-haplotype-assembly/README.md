# Tensor-factorization haplotype assembly

Haplotype assembly reconstructs the $k$ chromosome copies of a diploid or polyploid individual from sequencing reads that each cover a few variant sites. Encoding alleles as one-hot fibres of a binary tensor turns the minimum error correction (MEC) criterion into a constrained low-rank matrix completion problem, solvable by alternating minimization with recovery guarantees.

- [Dissimilarity of two fibres](mismatch.md)
- [Minimum error correction score](mec-score.md)
- [Unfolded read tensor](read-matrix.md)
- [Unfolded haplotype tensor](haplotype-matrix.md)
- [Projection onto the covered fibres](mask.md)
- [Masked factorization objective](objective.md)
- [Minimum error correction as structured low-rank factorization](minimum-error-correction-as-structured-low-rank-factorization.md)

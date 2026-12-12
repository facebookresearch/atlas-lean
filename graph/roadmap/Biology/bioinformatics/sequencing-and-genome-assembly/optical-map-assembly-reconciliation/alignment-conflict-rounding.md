# Alignment Conflict Rounding

For finite molecule and contig types with decidable equality, let `E` be the conflicts from
the two report families and let all confidence weights be nonnegative. If `x` is LP-optimal
for `E`, `L` lists exactly the alignments at or above `1/4` in any order (including decreasing
LP value), and `D` covers `E`, the pruned set covers `E` and weighs at most four times `D`.

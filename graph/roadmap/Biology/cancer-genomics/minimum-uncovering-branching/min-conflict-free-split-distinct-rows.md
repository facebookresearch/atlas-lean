# Min Conflict Free Split Distinct Rows

`η(M)`, the optimum of the **minimum distinct conflict-free row split** problem (MDCRS) for a
binary matrix `M` with finitely many columns (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018,
Section 1): the infimum `sInf` of the numbers of distinct rows of the conflict-free row splits
`M' : Matrix (Fin m') κ Bool` of `M`. When `M` also has finitely many rows the infimum is
attained, so `η(M)` is the least number of distinct rows of a conflict-free row split of `M`
(`exists_minConflictFreeSplitDistinctRows`).

# Min Conflict Free Split Rows

`γ(M)`, the optimum of the **minimum conflict-free row split** problem (MCRS) for a binary
matrix `M` (Hujdurović, Husić, Milanič, Rizzi and Tomescu 2018, Section 1): the infimum `sInf` of
the numbers `m'` of rows of the conflict-free row splits `M' : Matrix (Fin m') κ Bool` of `M`.
When `M` has finitely many rows and columns the infimum is attained, so `γ(M)` is the least
number of rows of a conflict-free row split of `M` (`exists_minConflictFreeSplitRows`).

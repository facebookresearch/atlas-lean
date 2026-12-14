# Contains Permutation Matrix

A binary matrix contains the permutation matrix with ones at `(i, π i)` if there
are increasing selected rows with a one in each selected column, whose sequence has
relative order `π`. Both sequences have length `k`, so `ContainsPatternSeq` uses the
whole column sequence. Other entries of the selected submatrix are unrestricted.

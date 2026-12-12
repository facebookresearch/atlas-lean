# Missegregation generator

The $N \times N$ real matrix $J$ indexed by the copy numbers
$c, d \in \{1, \dots, N\}$, with $J_{cc} = -c$, $J_{cd} = c/2$ when $|c - d| = 1$, and
$J_{cd} = 0$ when $|c - d| \ge 2$. The index `k : Fin N` stands for the copy number $k + 1$, so
`generator N k l` is $J_{k+1, l+1}$. The matrix is tridiagonal but not symmetric:
$J_{c,c+1} = c/2$ while $J_{c+1,c} = (c+1)/2$. For $N = 0$ it is the empty matrix.

## Sources

- S. Elizalde, A. M. Laughney and S. F. Bakhoum, PLoS Comput. Biol. 14 (2018), e1006447 (PMC6150543), Results, "Mathematical analysis of the basic model", Eq. (2), <https://doi.org/10.1371/journal.pcbi.1006447>.

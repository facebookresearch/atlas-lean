# Conditional

Conditional first-order length for a pattern with counts `(i,j)`. The flags `u,v` say whether
the respective pairs reach the ancestor separately; `t,s` are split times and `n,m` are
within-branch coalescence ages (or their conditional means). Add `daughter u t n i` if `j = 0`,
`daughter v s m j` if `i = 0`, and the sum over `r = 1,2,3` of `restriction u v i j r * b r`. Here
`b r` is the ancestral length subtending `r` of four exchangeable slots. This is a length per unit
rate, not a finite-rate probability.

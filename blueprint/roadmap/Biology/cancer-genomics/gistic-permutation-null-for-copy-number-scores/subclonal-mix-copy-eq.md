# Affine form of the subclonal mixture copy number

**Affine form of the subclonal mixture copy number** (derived from Adalsteinsson et al. 2017,
Eqs. 1 and 2). The subclonal mixture copy number
`subclonalMixCopy n c s = 2n + 2s(1 - n) + (1 - s)(1 - n)c` equals `(1 - s)(2n + (1 - n)c) + 2s`,
where `2n + (1 - n)c = mixCopy (1 - n) c` is the mixture copy number of the clonal event, for all
real `n` and `s`. So it is affine in `s`, with the clonal value at `s = 0` and the diploid value `2`
at `s = 1` (`subclonalMixCopy_zero`, `subclonalMixCopy_one`).

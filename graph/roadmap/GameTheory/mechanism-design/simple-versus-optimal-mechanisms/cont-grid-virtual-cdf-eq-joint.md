# Cont Grid Virtual CDF eq joint

For `γ ≥ 1` and `x ≥ 0`, `contGridVirtualCDF γ n x` is the probability, under the product
`Measure.pi (contGridVirtualLaw hγ n)` of the grid buyers' virtual-value laws, of the closed box
where every virtual value is at most `x`. It need not hold at negative thresholds: below the low
atom of any buyer the box has probability zero, while the product is positive.

## Sources

- Jin, Lu, Qi, Tang and Xiao, arXiv:1811.00763v1, Appendix D, Eq. (28). The restriction `v_i > x` in its product omits a buyer at `x = v_i`, as in the closed box here.

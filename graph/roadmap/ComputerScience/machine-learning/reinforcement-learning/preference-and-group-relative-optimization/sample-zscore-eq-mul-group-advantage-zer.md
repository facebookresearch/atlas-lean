# Sample z-score as a rescaled unregularized group estimate

For the rewards `r : ι → ℝ` of a
finite group of `G = card ι` responses, the estimate for `ε = 0` with the divisor `G - 1` is the
sample z-score `sampleZScore r i = (r_i - r̄) / s'`, with `s'` the standard deviation with divisor
`G - 1`, and it is `√((G - 1) / G)` times the estimate `Â_i` for `ε = 0`, with no hypothesis on the
group: when its empirical variance is `0`, a single response included, both sides are `0` by
`t / 0 = 0`.

## Sources

- Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, which divides by the group standard deviation without fixing its divisor; it does not state this factor.

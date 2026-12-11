# Unregularized group estimate as the standardized reward

For the rewards `r : ι → ℝ` of a
finite group, the group estimate for `ε = 0` is the standardization of the rewards,
`Â_i = (r_i - r̄) / s` (`standardize r i`), where `s = √(s²)` is the standard deviation with divisor
`G = card ι` and `t / 0 = 0` when `s = 0`.

## Sources

- Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, which normalizes the rewards of a group by subtracting the group average and dividing by the group standard deviation, without fixing its divisor.

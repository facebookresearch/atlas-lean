# Group estimate with the divisor G - 1 as a rescaled estimate

For the rewards `r : ι → ℝ`
of a finite group of `G = card ι` responses and `ε : ℝ` with `s² + ε > 0`, where `s²` is the
empirical variance with divisor `G`, using instead the empirical variance `s'²` with divisor
`G - 1` (`sampleVarUnbiased r`) multiplies every estimate by the same factor, which depends on `G`,
`s` and `ε` only: `(r_i - r̄) / √(s'² + ε) = √((s² + ε) / (G / (G - 1) * s² + ε)) * Â_i`, where
`G / (G - 1)` is `0` for `G = 1` by `t / 0 = 0`.

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*, ICLR 2026, Section 2, and Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, form the estimate from the standard deviation of the group without fixing its divisor; neither states this factor.

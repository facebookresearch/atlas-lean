# Group estimate of the group-relative advantage

Let $\iota$ be a finite set of $G$ indices,
$(r_i)_{i \in \iota}$ real rewards and $\varepsilon$ a real number. The group estimate for the index
$i$ is

$$
\hat A_i = \frac{r_i - \bar r}{\sqrt{s^2 + \varepsilon}}, \qquad
  \bar r = \frac{1}{G} \sum_{j \in \iota} r_j, \quad
  s^2 = \frac{1}{G} \sum_{j \in \iota} (r_j - \bar r)^2,
$$

the group mean and the empirical variance with divisor $G$; $\sqrt{t} = 0$ for $t < 0$, $t / 0 = 0$,
and both are $0$ for an empty group. In group relative policy optimization the rewards are
$r_i = r(x, y_i)$ for $G \ge 2$ responses $y_1, \dots, y_G$ to a prompt $x$, drawn independently
from the distribution $\alpha(\cdot \mid x)$ of a sampling policy.

In Lean the rewards are `r : ι → ℝ`, the group mean is `sampleMean r` and the empirical variance
`sampleVar r`.

## Sources

- Y. Mroueh, N. Dupuis, B. Belgodere, A. Nitsure, M. Rigotti, K. Greenewald, J. Navratil, J. Ross and J. Rios, *Revisiting Group Relative Policy Optimization: Insights into On-Policy and Off-Policy Training*, ICLR 2026, Section 2, which forms the estimate from the empirical mean and standard deviation of the group and $\varepsilon$; Z. Shao, P. Wang, Q. Zhu, R. Xu, J. Song, X. Bi, H. Zhang, M. Zhang, Y. K. Li, Y. Wu and D. Guo, *DeepSeekMath: Pushing the Limits of Mathematical Reasoning in Open Language Models*, arXiv:2402.03300v3, Section 4.1.2, which divides by the group standard deviation (the case $\varepsilon = 0$). Neither source fixes the divisor of the empirical variance, which is $G$ here.

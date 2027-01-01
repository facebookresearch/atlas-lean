# Group-relative REINFORCE as a gradient step on a consistency loss

For any group of responses to one prompt, however the responses were sampled, the group-relative REINFORCE direction (each reward minus the group mean, times the score function) is a positive multiple of minus the gradient of a pairwise consistency loss at the current policy.

Let $x$ be a prompt, $y_1, \dots, y_K$ ($K \in \mathbb{N}$) responses with rewards $r_i = r(x, y_i)$ and mean $\bar r = \frac1K \sum_j r_j$, let $\pi_\theta$ be a policy parameterized by $\theta$ in an open subset of $\mathbb{R}^d$ with $\theta \mapsto \log \pi_\theta(y_i \mid x)$ differentiable at the current parameter $\theta_t$ (Yao et al. assume $K \ge 2$ and $\pi_{\theta_t}(y_i \mid x) > 0$; the identity without those extra hypotheses is derived here), and let $\tau > 0$. The **group-relative REINFORCE** direction is

$$g = \frac{1}{K} \sum_{i=1}^{K} (r_i - \bar r)\, \nabla_\theta \log \pi_\theta(y_i \mid x)\big|_{\theta = \theta_t},$$

whose baseline is the group mean, including the response's own reward. With $a_i(\theta) = r_i - \tau\bigl(\log \pi_\theta(y_i \mid x) - \log \pi_{\theta_t}(y_i \mid x)\bigr)$ define the pairwise consistency loss

$$\hat L(\theta) = \frac{1}{K^2} \sum_{1 \le i < j \le K} \frac{(a_i(\theta) - a_j(\theta))^2}{(1+\tau)^2}.$$

Then

$$-\nabla_\theta \hat L(\theta_t) = \frac{2\tau}{(1+\tau)^2}\, g.$$

No assumption is made on the distribution of $y_1, \dots, y_K$.

## Sources

- C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its Friends*, International Conference on Learning Representations (ICLR 2026), Section 1, equation (1a), and Section 2.2, equations (3) to (7). [publisher page](https://proceedings.iclr.cc/paper_files/paper/2026/hash/6cad062f78120689e8a678b8af9c6d92-Abstract-Conference.html)

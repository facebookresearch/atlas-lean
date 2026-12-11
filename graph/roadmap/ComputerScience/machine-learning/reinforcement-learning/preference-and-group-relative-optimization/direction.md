# Group-relative REINFORCE direction

Let $x$ be a prompt, $y_i$ ($i$ in `Fin K`)
responses with rewards $r_i = r(x, y_i)$ and group mean $\bar r = \frac{1}{K} \sum_j r_j$, and
`π θ x y` a real function of a parameter $\theta$ in a real Hilbert space $E$, standing for the
policy $\pi_\theta(y \mid x)$. At a parameter $\theta_t$ the group-relative REINFORCE direction is

$$g = \frac{1}{K} \sum_i (r_i - \bar r)\,
  \nabla_\theta \log \pi_\theta(y_i \mid x)\big|_{\theta = \theta_t},$$

whose baseline is the group mean, the response's own reward included. Here $\nabla$ is
`gradient`, which is $0$ at a point where the function is not differentiable, $\log$ is
`Real.log`, with $\log 0 = 0$ and $\log(-a) = \log a$, and $\frac{1}{K} = 0$ when $K = 0$.

## Sources

- C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its Friends*, ICLR 2026, Section 1, equation (1a).

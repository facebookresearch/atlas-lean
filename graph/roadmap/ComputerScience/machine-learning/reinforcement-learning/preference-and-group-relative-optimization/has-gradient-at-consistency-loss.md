# Group-relative REINFORCE is a gradient step on a pairwise consistency loss

Let $x$ be
a prompt, $y_i$ ($i$ in `Fin K`) responses with rewards $r_i = r(x, y_i)$, `π θ x y` a real
function of a parameter $\theta$ in a real Hilbert space $E$ (such as $\mathbb{R}^d$), standing
for the policy $\pi_\theta(y \mid x)$, and $\theta_t$ a parameter at which each
$\theta \mapsto \log \pi_\theta(y_i \mid x)$ is differentiable. Then for every real $\tau$ the
pairwise consistency loss $\hat L$ (`consistencyLoss`) has a gradient at $\theta_t$, and

$$-\nabla_\theta \hat L(\theta_t) = \frac{2\tau}{(1+\tau)^2}\, g,$$

where $g$ is the group-relative REINFORCE direction at $\theta_t$ (`direction`). No assumption
is made on how the responses were sampled, and none of $K \ge 2$, $\tau > 0$ or
$\pi_{\theta_t}(y_i \mid x) > 0$ is needed: $\log$ is `Real.log`, and for $\tau = -1$ both sides
are $0$, a quotient by $0$ being $0$. The hypotheses concern the point $\theta_t$ alone, so a
policy defined on an open set containing $\theta_t$ can be extended outside it without changing
either side.

## Sources

- C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its Friends*, ICLR 2026, Section 1, equation (1a), and Section 2.2, equation (6) and Step 3, which derives equation (7) for a regularization coefficient $\tau > 0$.

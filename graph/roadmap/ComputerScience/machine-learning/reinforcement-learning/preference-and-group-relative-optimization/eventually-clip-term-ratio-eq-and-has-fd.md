# PPO clipped terms are locally constant beyond the clipping range on the advantage's side

Let $E$ be a real normed space, such as $\mathbb{R}^d$, let `π θ s a` be a real function of
$\theta \in E$, standing for the probability mass or the density $\pi_\theta(a \mid s)$ of a
policy, and let $\theta_{\mathrm{old}} \in E$, $\epsilon \ge 0$, and $t$ a timestep of a batch,
with state $s_t$, action $a_t$ and real advantage estimate $\hat A_t$. Write
$r_t(\theta) = \pi_\theta(a_t \mid s_t) / \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$, a quotient by
$0$ being $0$, and $\ell_t(\theta) = \min(r_t(\theta) \hat A_t, c_t(\theta) \hat A_t)$ with
$c_t(\theta) = \mathrm{clip}(r_t(\theta), 1-\epsilon, 1+\epsilon)$ and
$\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$, the term of $t$ in the clipped surrogate
objective (`clippedSurrogate`). Suppose that $\theta \mapsto r_t(\theta)$ is continuous at a point
$\theta_0 \in E$, and that $r_t(\theta_0) < 1-\epsilon$ and $\hat A_t < 0$, or
$r_t(\theta_0) > 1+\epsilon$ and $\hat A_t > 0$. Then $\ell_t(\theta) = \ell_t(\theta_0)$ for every
$\theta$ in a neighbourhood of $\theta_0$, and $\ell_t$ is differentiable at $\theta_0$ with
derivative $0$.

## Sources

- Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, which states that the gradient of the term with respect to $\theta$ is zero under the clipping condition of equations (7a) and (7b), whose inequalities on the ratio are not strict; the theorem here takes $r_t(\theta_0)$ strictly outside the clipping range, as at an endpoint the term can have a kink.

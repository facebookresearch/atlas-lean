# Pairwise consistency loss of group-relative REINFORCE

Let $x$ be a prompt, $y_i$
($i$ in `Fin K`) responses with rewards $r_i = r(x, y_i)$, `π θ x y` a real function of a
parameter $\theta$, standing for the policy $\pi_\theta(y \mid x)$, $\theta_t$ the current
parameter and $\tau$ a real coefficient. With
$a_i(\theta) = r_i - \tau\,(\log \pi_\theta(y_i \mid x) - \log \pi_{\theta_t}(y_i \mid x))$, the
pairwise consistency loss is the function

$$\hat L(\theta) = \frac{1}{K^2} \sum_{i < j} \frac{(a_i(\theta) - a_j(\theta))^2}{(1+\tau)^2},$$

the sum running over the pairs of indices $i < j$. Here $\log$ is `Real.log`, with $\log 0 = 0$
and $\log(-a) = \log a$, and a quotient by $0$ is $0$.

## Sources

- C. Yao, Y. Chen, Y. Sun, Y. Chen, W. Zhang, X. Pan, Y. Li and B. Ding, *Group-Relative REINFORCE Is Secretly an Off-Policy Algorithm: Demystifying Some Myths About GRPO and Its Friends*, ICLR 2026, Section 2.2, equation (6).

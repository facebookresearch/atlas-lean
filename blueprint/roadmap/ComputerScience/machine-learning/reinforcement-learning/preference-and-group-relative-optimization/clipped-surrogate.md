# Clipped surrogate objective of proximal policy optimization

Let $T$ be a finite batch of
timesteps $t$, with states $s_t$, actions $a_t$ and real advantage estimates $\hat A_t$, let
`π θ s a` be a real function of a parameter $\theta$, standing for the probability mass or the
density $\pi_\theta(a \mid s)$ of a policy, and let $\theta_{\mathrm{old}}$ be a parameter and
$\epsilon$ a real number. With the ratio
$r_t(\theta) = \pi_\theta(a_t \mid s_t) / \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$, the clipped
surrogate objective is the function

$$L^{\mathrm{CLIP}}(\theta) = \hat{\mathbb{E}}_t\Bigl[\min\bigl(r_t(\theta)\, \hat A_t,\
  \mathrm{clip}(r_t(\theta), 1-\epsilon, 1+\epsilon)\, \hat A_t\bigr)\Bigr],$$

where $\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$ and $\hat{\mathbb{E}}_t$ is the average over
the batch (`Finset.expect`). A quotient by $0$ is $0$, and the average over an empty batch is $0$.

## Sources

- J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Section 2.1 (the empirical average $\hat{\mathbb{E}}_t$ over a finite batch) and Section 3 (the ratio $r_t$ and equation (7)).

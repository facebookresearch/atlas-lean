# Clipped surrogate objective of proximal policy optimization

Let $T$ be a finite batch of
timesteps $t$, with states $s_t$, actions $a_t$ and real advantage estimates $\hat A_t$. For every
parameter $\theta$, in any set, every state $s$ and every action $a$, let $\pi_\theta(a \mid s)$ be
a real number, standing for the probability mass or the density of a policy, and let
$\theta_{\mathrm{old}}$ be a parameter and $\epsilon$ a real number. With the ratio
$r_t(\theta) = \pi_\theta(a_t \mid s_t) / \pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)$, the clipped
surrogate objective is the function

$$L^{\mathrm{CLIP}}(\theta) = \hat{\mathbb{E}}_t\Bigl[\min\bigl(r_t(\theta)\, \hat A_t,\
  \mathrm{clip}(r_t(\theta), 1-\epsilon, 1+\epsilon)\, \hat A_t\bigr)\Bigr],$$

where $\mathrm{clip}(u, a, b) = \min(\max(u, a), b)$ and $\hat{\mathbb{E}}_t$ is the average over
the batch. A quotient by $0$ is $0$, and the average over an empty batch is $0$.

In Lean $\pi_\theta(a \mid s)$ is `π θ s a`, for `π : Θ → S → A → ℝ`, and the average is
`Finset.expect`.

## Remarks

The source's claims beyond the statement above. Schulman and coauthors define the probability ratio
$r_t(\theta) = \frac{\pi_\theta(a_t \mid s_t)}{\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)}$, which
equals $1$ at $\theta_{\mathrm{old}}$, and treat $\epsilon$ as a hyperparameter, for example
$\epsilon = 0.2$ (Section 3, p. 3). They explain that the minimum of the clipped and unclipped terms
makes the objective a lower, pessimistic bound on the unclipped one, which ignores a change of the
ratio when it would improve the objective and counts it when it makes the objective worse, and they
state that $L^{CLIP}$ and the unclipped objective $L^{CPI}$ of equation (6) agree to first order
around $\theta_{\mathrm{old}}$, where $r = 1$, and differ as $\theta$ moves away from it
(Section 3, p. 3). They read $\hat{\mathbb{E}}_t$ as the empirical average over a finite batch of
samples, in an algorithm that alternates sampling and optimization (Section 2.1, p. 2); in their
algorithm, each of $N$ parallel actors collects $T$ timesteps per iteration, and the surrogate on
these $NT$ timesteps is then optimized for $K$ epochs with minibatch SGD or Adam (Section 5,
p. 5). The source is an unrefereed preprint.

## Sources

- J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Section 2.1 (the empirical average $\hat{\mathbb{E}}_t$ over a finite batch), Section 3 (the ratio $r_t$ and equation (7)) and Section 5. The source takes $\pi_\theta$ to be the probability mass or density of a policy and $\epsilon$ a hyperparameter, and gives no value to a quotient by $0$ or to an average over an empty batch; here $\pi_\theta(a \mid s)$ and $\epsilon$ are any real numbers.

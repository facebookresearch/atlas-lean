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

## Remarks

The source's claims beyond the statement above. Schulman and coauthors set
$r_t(\theta) = \frac{\pi_\theta(a_t \mid s_t)}{\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)}$, so that,
for nonzero old mass or density, $r_t(\theta_{\mathrm{old}}) = 1$, and suggest $\epsilon = 0.2$ as a
value of this hyperparameter (Section 3, p. 3). By their account, $L^{\mathrm{CLIP}}$ never exceeds
the objective $L^{CPI}$ of equation (6) without clipping: moves of $r_t$ that would raise the
objective past the clipping range are not rewarded, while for $\epsilon \ge 0$ termwise decreases
from the old ratio $1$ are fully counted. For $\epsilon > 0$ and differentiable ratios
equal to $1$ at the old parameter, both objectives agree near it and may differ farther away; the
source says that they coincide to first order there (Section 3, p. 3). In their
setting $\hat{\mathbb{E}}_t$ averages over a finite
set of timesteps collected before each optimization phase, sampling and optimization taking turns
(Section 2.1, p. 2); each iteration of their algorithm gathers $T$ timesteps from each of $N$
actors running in parallel and then runs $K$ epochs of minibatch SGD or Adam on the surrogate built
from these $NT$ timesteps (Section 5, p. 5). The source is an unrefereed preprint.

## Sources

- J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Section 2.1 (the batch average $\hat{\mathbb{E}}_t$), Section 3 (the ratio $r_t$ and equation (7)) and Section 5. The source takes $\pi_\theta$ to be the probability mass or density of a policy and $\epsilon$ a hyperparameter, and gives no value to a quotient by $0$ or to an average over an empty batch; here $\pi_\theta(a \mid s)$ and $\epsilon$ are any real numbers.

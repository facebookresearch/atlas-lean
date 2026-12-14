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

The source's claims beyond the statement above. Schulman and coauthors write: "Let $r_t(\theta)$ denote the probability ratio
$r_t(\theta) = \frac{\pi_\theta(a_t \mid s_t)}{\pi_{\theta_{\mathrm{old}}}(a_t \mid s_t)}$, so
$r(\theta_{\mathrm{old}}) = 1$." (Section 3, p. 3), "where epsilon is a hyperparameter, say,
$\epsilon = 0.2$." (Section 3, p. 3) and "Finally, we take the minimum of the clipped and unclipped
objective, so the final objective is a lower bound (i.e., a pessimistic bound) on the unclipped
objective. With this scheme, we only ignore the change in probability ratio when it would make the
objective improve, and we include it when it makes the objective worse. Note that
$L^{CLIP}(\theta) = L^{CPI}(\theta)$ to first order around $\theta_{\mathrm{old}}$ (i.e., where
$r = 1$), however, they become different as $\theta$ moves away from $\theta_{\mathrm{old}}$."
(Section 3, p. 3), where $L^{CPI}$ is the unclipped objective of equation (6). On the batch:
"Here, the expectation $\hat{\mathbb{E}}_t[\dots]$ indicates the empirical average over a finite
batch of samples, in an algorithm that alternates between sampling and optimization." (Section 2.1,
p. 2) and "Each iteration, each of $N$ (parallel) actors collect
$T$ timesteps of data. Then we construct the surrogate loss on these $NT$ timesteps of data, and
optimize it with minibatch SGD (or usually for better performance, Adam [KB14]), for $K$ epochs."
(Section 5, p. 5). The source is an unrefereed preprint.

## Sources

- J. Schulman, F. Wolski, P. Dhariwal, A. Radford and O. Klimov, *Proximal Policy Optimization Algorithms*, preprint, arXiv:1707.06347v2, 2017, Section 2.1 (the empirical average $\hat{\mathbb{E}}_t$ over a finite batch), Section 3 (the ratio $r_t$ and equation (7)) and Section 5. The source takes $\pi_\theta$ to be the probability mass or density of a policy and $\epsilon$ a hyperparameter, and gives no value to a quotient by $0$ or to an average over an empty batch; here $\pi_\theta(a \mid s)$ and $\epsilon$ are any real numbers.

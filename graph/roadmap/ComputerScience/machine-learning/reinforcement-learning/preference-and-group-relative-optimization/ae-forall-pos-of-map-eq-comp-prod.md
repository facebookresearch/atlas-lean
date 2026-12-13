# Sampled PPO actions have positive old-policy mass or density almost surely

Let $S$ and
$A$ be measurable spaces of states and actions, $\nu$ a measure on $A$ (such as the counting
measure on a finite set, or Lebesgue measure on $\mathbb{R}^m$), `π θ s a` a real function standing
for the probability mass or the density $\pi_\theta(a \mid s)$ of a policy, $\theta_{\mathrm{old}}$
a parameter such that $(s, b) \mapsto \pi_{\theta_{\mathrm{old}}}(b \mid s)$ is jointly
measurable, and $\kappa$ a kernel from $S$ to $A$ such that, for every state $s$, $\kappa(s)$ is
the measure with density $b \mapsto \max(\pi_{\theta_{\mathrm{old}}}(b \mid s), 0)$ with respect
to $\nu$. Let $P$ be a measure on a measurable space $\Omega$ and, for each $t$ of a countable set,
let $s_t : \Omega \to S$ and $a_t : \Omega \to A$ be measurable maps such that the image of $P$
under $\omega \mapsto (s_t(\omega), a_t(\omega))$ is the composition-product $\mu_t \otimes \kappa$
of a measure $\mu_t$ on $S$ with $\kappa$; when $P$ is a probability measure and $\kappa$ a Markov
kernel, this says that, given $s_t$, the action $a_t$ is drawn from
$\pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t)$. Then for $P$-almost every $\omega$,
$\pi_{\theta_{\mathrm{old}}}(a_t(\omega) \mid s_t(\omega)) > 0$ for every $t$.

## Sources

- Y. Wang, H. He and X. Tan, *Truly Proximal Policy Optimization*, Proceedings of the 35th Conference on Uncertainty in Artificial Intelligence (UAI 2019), PMLR 115, Section 4, which samples the actions as $a_t \sim \pi_{\theta_{\mathrm{old}}}(\cdot \mid s_t)$; the source does not state this result.

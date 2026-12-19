# Mutual-information attention cost

The mutual-information cost prices an information structure by how much it reduces Shannon entropy about the state on average, scaled by a unit cost of attention; it is the benchmark cost of rational inattention.

**Setting.** $\Omega$ is a finite state space with prior $\mu\in\Delta(\Omega)$. An information structure is a finite signal set $S$ with likelihoods $\pi(s\mid\omega)\ge0$, $\sum_s\pi(s\mid\omega)=1$. Let $P(s)=\sum_\omega\mu(\omega)\pi(s\mid\omega)$ and, for $P(s)>0$, posteriors $\gamma_s(\omega)=\mu(\omega)\pi(s\mid\omega)/P(s)$. Shannon entropy is $H(\gamma)=-\sum_\omega\gamma(\omega)\ln\gamma(\omega)$ with $0\ln0=0$.

**Definition (Mutual-information cost).** For $\lambda>0$,

$$
K(\pi;\mu)=\lambda\Bigl(H(\mu)-\sum_{s:\,P(s)>0}P(s)\,H(\gamma_s)\Bigr)=\lambda\,I(\omega;s).
$$

**Conventions.** Information is measured in nats. By concavity of $H$, $0\le I(\omega;s)\le H(\mu)$, with $I=0$ exactly when every posterior equals the prior. For jointly distributed real random variables with a joint density, $I$ is defined as $\mathbb{E}\bigl[\ln\frac{f_{XY}}{f_Xf_Y}\bigr]$.

## Depends on

None.

## Proof depends on

None.

## Sources

- [Implications of rational inattention](https://doi.org/10.1016/s0304-3932(03)00029-1) — Sims, C. A. (2003), Journal of Monetary Economics 50, 665–690.

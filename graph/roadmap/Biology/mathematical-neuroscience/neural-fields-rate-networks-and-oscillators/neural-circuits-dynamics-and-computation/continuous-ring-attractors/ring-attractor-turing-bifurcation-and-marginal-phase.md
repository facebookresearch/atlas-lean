# Turing bifurcation and marginal bump equilibria of the ring attractor

Under uniform positive drive, the homogeneous state of the Ben-Yishai ring model loses stability to the first angular Fourier mode at the exact threshold $J_2 = 2$, bifurcating into a circle of localized bump equilibria whose half-width satisfies an exact implicit equation.

**Theorem.** Consider the Ben-Yishai ring model with uniform constant external drive $I^{\mathrm{ext}}(\theta) \equiv I_0 > 0$, $J_0 \ge 0$, $J_2 > 0$, and $\tau > 0$.

1. *Homogeneous equilibrium and instability threshold:* There is a unique spatially uniform positive fixed point $m_{\mathrm{hom}} = I_0 / (1 + J_0) > 0$. In the linearization about $m_{\mathrm{hom}}$, the zeroth Fourier mode has eigenvalue $-(1 + J_0)/\tau < 0$, the first harmonic modes $\cos\theta, \sin\theta$ have degenerate eigenvalue $(J_2/2 - 1)/\tau$, and every higher harmonic ($k \ge 2$) has eigenvalue $-1/\tau < 0$. Hence $m_{\mathrm{hom}}$ is linearly stable for $0 < J_2 < 2$ and unstable for $J_2 > 2$.
2. *Marginal bump family ($J_2 > 2$):* Whenever $J_2 > 2$, the half-width equation

    $$
    \frac{J_2}{2\pi}\left(\theta_c - \frac{1}{2}\sin(2\theta_c)\right) = 1
    $$

    has a unique root $\theta_c \in (0, \pi)$. Define

    $$
    D(\theta_c) = \frac{J_0}{\pi}(\sin\theta_c - \theta_c\cos\theta_c) - \cos\theta_c.
    $$

    Whenever $D(\theta_c) > 0$ (which holds automatically for $2 < J_2 < 4$, where $\theta_c \in (\pi/2, \pi)$, and for sufficiently large $J_0$ when $J_2 \ge 4$), for every peak angle $\theta_0 \in \mathbb{S}^1$ there exists a localized bump equilibrium $m(\theta) = A[\cos(\theta - \theta_0) - \cos\theta_c]_+$ with positive amplitude $A = I_0 / D(\theta_c) > 0$.

**Derivation.** Substituting $m(\theta) = m_{\mathrm{hom}} + \delta m_k e^{ik\theta}$ and integrating against $-J_0 + J_2\cos(\theta - \theta')$ yields $\tau \dot{\delta m}_0 = -(1 + J_0)\delta m_0$, $\tau \dot{\delta m}_{\pm 1} = (J_2/2 - 1)\delta m_{\pm 1}$, and $\tau \dot{\delta m}_k = -\delta m_k$ for $|k| \ge 2$. For a bump centered at $\theta_0 = 0$, matching the cosine coefficient gives

$$
A = J_2 m_1 = \frac{A J_2}{2\pi}\int_{-\theta_c}^{\theta_c} \cos\phi(\cos\phi - \cos\theta_c)\, d\phi = \frac{A J_2}{2\pi}\left(\theta_c - \frac{1}{2}\sin(2\theta_c)\right).
$$

Because $g(\theta_c) = \theta_c - \frac{1}{2}\sin(2\theta_c)$ is strictly increasing from $0$ to $\pi$ on $(0, \pi)$ with $g'(\theta_c) = 2\sin^2\theta_c > 0$, $J_2 g(\theta_c)/(2\pi) = 1$ has a unique root $\theta_c \in (0, \pi)$ for every $J_2 > 2$.

## Depends on

- [Ben-Yishai–Bar-Or–Sompolinsky continuous ring attractor model](ben-yishai-ring-attractor-model.md)

## Proof depends on

- [Ben-Yishai–Bar-Or–Sompolinsky continuous ring attractor model](ben-yishai-ring-attractor-model.md)

## Sources

- R. Ben-Yishai, R. L. Bar-Or, and H. Sompolinsky, "Theory of orientation tuning in visual cortex," *Proceedings of the National Academy of Sciences* 92(9) (1995), 3844–3848, Eqs. (7)–(13). <https://doi.org/10.1073/pnas.92.9.3844>
- D. Hansel and H. Sompolinsky, "Modeling feature selectivity in local cortical circuits," in *Methods in Neuronal Modeling*, 2nd ed., eds. C. Koch and I. Segev, MIT Press, 1998, Ch. 13, pp. 499–567.

# Ben-Yishai–Bar-Or–Sompolinsky continuous ring attractor model

The Ben-Yishai–Bar-Or–Sompolinsky ring model is a continuum rate equation on the circle with first-harmonic cosine connectivity and threshold-linear activation ($O(2)$-invariant under uniform input), serving as the canonical model of orientation selectivity and head direction.

**Definition.** Let $\mathbb{S}^1 = \mathbb{R} / 2\pi\mathbb{Z}$ parametrize preferred stimulus angles $\theta \in [-\pi, \pi)$. Fix a rate time constant $\tau > 0$, uniform inhibitory strength $J_0 \ge 0$, cosine excitatory modulation strength $J_2 > 0$, and external input $I^{\mathrm{ext}}(\theta, t) \in \mathbb{R}$. Define the rotationally invariant synaptic kernel

$$
J(\theta - \theta') = -J_0 + J_2 \cos(\theta - \theta')
$$

and threshold-linear gain $[h]_+ = \max(h, 0)$. The *Ben-Yishai ring attractor equation* for the firing-rate profile $m(\cdot, t) : \mathbb{S}^1 \to [0, \infty)$ is

$$
\tau\,\frac{\partial m(\theta, t)}{\partial t} = -m(\theta, t) + \left[\int_{-\pi}^{\pi} J(\theta - \theta')\, m(\theta', t)\, \frac{d\theta'}{2\pi} + I^{\mathrm{ext}}(\theta, t)\right]_+.
$$

**Low-dimensional order parameters.** Because $J$ contains only zeroth and first angular harmonics, the recurrent synaptic input depends on $m$ solely through the mean rate $m_0(t) = (2\pi)^{-1}\int_{-\pi}^{\pi} m(\theta, t)\, d\theta$ and complex first Fourier mode

$$
m_1(t) e^{i\psi(t)} = \frac{1}{2\pi}\int_{-\pi}^{\pi} m(\theta, t)\, e^{i\theta}\, d\theta.
$$

## Depends on

None.

## Proof depends on

None.

## Sources

- R. Ben-Yishai, R. L. Bar-Or, and H. Sompolinsky, "Theory of orientation tuning in visual cortex," *Proceedings of the National Academy of Sciences* 92(9) (1995), 3844–3848, Eqs. (1)–(5). <https://doi.org/10.1073/pnas.92.9.3844>
- D. Hansel and H. Sompolinsky, "Modeling feature selectivity in local cortical circuits," in *Methods in Neuronal Modeling*, 2nd ed., eds. C. Koch and I. Segev, MIT Press, 1998, Ch. 13, pp. 499–567.

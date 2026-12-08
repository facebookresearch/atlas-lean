# Tilting through a transformation

This page concerns sampling the exponentially tilted law of a transformed random variable $Y = h(X)$ when the law of $X$ is easy to handle but the law of $Y$ is not, as for the stimulation rates $w(\mathcal{T})$ of the T-cell model.

**Setting.** Let $X$ be an $\mathbb{R}^d$-valued random variable with law $\mu$. Let $h : \mathbb{R}^d \to \mathbb{R}^d$ be $\mu$-measurable, and let $Y = h(X)$, with law $\nu = \mu \circ h^{-1}$. Assume $\mathbb{E}_\mu\, e^{\langle\vartheta, h(X)\rangle}$ is finite. Let $\tilde\mu^{\vartheta}$ be the law with $d\tilde\mu^{\vartheta}/d\mu(x) = e^{\langle\vartheta, h(x)\rangle}/\mathbb{E}_\mu\, e^{\langle\vartheta, h(X)\rangle}$, and let $\tilde X^{\vartheta}$ have law $\tilde\mu^{\vartheta}$. The $\vartheta$-tilted law of $Y$ is $\nu^{\vartheta}$, with $d\nu^{\vartheta}/d\nu(y) = e^{\langle\vartheta, y\rangle}/\mathbb{E}_\nu\, e^{\langle\vartheta, Y\rangle}$.

**Theorem.** If $Y = h(X)$ and $X$ is tilted by $d\tilde\mu^{\vartheta}/d\mu(x) \propto e^{\langle\vartheta, h(x)\rangle}$, then $h(\tilde X^{\vartheta})$ has exactly the $\vartheta$-tilted law of $Y$.

**Application to the T-cell model.** A receptor–antigen binding with mean dwell time $\tau$ gives the stimulation rate $w(\tau) = \frac{1}{\tau}\, e^{-1/\tau}$. The dwell time $\mathcal{T}$ of an antigen type is random with density $f$ (for instance $f(\tau) = e^{-\tau/\bar\tau}/\bar\tau$, the $\mathrm{Exp}$ law with mean $\bar\tau$), and $z$ is the copy number weighting that antigen in the total stimulation. Hence the tilted stimulation rates $w(\mathcal{T})$ can be sampled by drawing dwell times from the explicitly tilted densities $\propto e^{\vartheta z\, w(\tau)}\, f(\tau)$, avoiding the singular density of $W = w(\mathcal{T})$.

## Sources

- Florian Lipsmeier, Ellen Baake, "Rare Event Simulation for T-cell Activation", Journal of Statistical Physics 134 (2009), 537–566, <https://doi.org/10.1007/s10955-008-9672-2>. Published version of arXiv:0901.2227, cited next; locators there refer to the arXiv version.
- Florian Lipsmeier, Ellen Baake, "Rare event simulation for T-cell activation", arXiv (2009). Theorem 3. <https://doi.org/10.48550/arXiv.0901.2227>

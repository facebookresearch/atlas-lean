# Weak-noise bounds on the SAO count in the stochastic FitzHugh–Nagumo model

This page concerns the stochastic FitzHugh–Nagumo model in the excitable regime when the noise is weak compared with the distance to the Hopf bifurcation. It asks how small the spiking parameter $1 - \lambda_0$ is, and how many small-amplitude oscillations (SAOs) separate two spikes on average.

**Model.** The stochastic FitzHugh–Nagumo equations for membrane potential $x$ and recovery variable $y$ are

$$dx_t = \frac{1}{\varepsilon}(x_t - x_t^3 + y_t)\,dt + \frac{\sigma_1}{\sqrt\varepsilon}\,dW^{(1)}_t, \qquad dy_t = (a - x_t - cy_t)\,dt + \sigma_2\,dW^{(2)}_t,$$

with real parameters $a$ and $c$, time-scale separation $\varepsilon \ll 1$, independent Wiener processes $W^{(1)}$ and $W^{(2)}$, and $\sigma_1, \sigma_2 > 0$. Let $\alpha_* = \sqrt{(1 - c\varepsilon)/3}$ and $\delta = a - \alpha_* - c(\alpha_*^3 - \alpha_*)$, small and positive in the excitable regime, where the deterministic system has a stable focus (quiescence) near a fold and spikes are large excursions. Between consecutive spikes the system performs small-amplitude oscillations (SAOs) around the focus, a mixed-mode pattern.

**Separatrix.** The *separatrix* is the negative-time orbit of the deterministic system ($\sigma_1 = \sigma_2 = 0$) through the local maximum $(-1/\sqrt3,\ 2/(3\sqrt3))$ of the nullcline $y = x^3 - x$.

**Markov chain of SAOs.** Fix a curve $\mathcal{F}$ transverse to the oscillations that crosses the separatrix. $\mathcal{F}^+$ is the part of $\mathcal{F}$ on the quiescent side, above the separatrix. The successive crossings $R_0, R_1, \dots$ of $\mathcal{F}$ define a substochastic Markov kernel $K$ on $\mathcal{F}$. Here $K(x, A)$ is the probability that the path started at $x \in \mathcal{F}$ completes one SAO and returns to $\mathcal{F}$ in the set $A$. The process is killed when it spikes instead of completing an SAO. $N$ is the number of SAOs between two spikes, that is, the first $n \ge 1$ at which $R_n$ is killed. For an initial distribution $\mu_0$ of $R_0$ on $\mathcal{F}$, $\mathbb{E}_{\mu_0}$ denotes expectation when $R_0$ is distributed by $\mu_0$. $\lambda_0$ is the principal eigenvalue of $K$, that is, its maximal eigenvalue, which is real and simple. By [Asymptotically geometric SAO count in the stochastic FitzHugh–Nagumo model](asymptotically-geometric-sao-count-in-the-stocha.md), $\lambda_0 < 1$.

**Theorem.** If $\varepsilon$ and $\delta/\sqrt\varepsilon$ are small (and $\delta \ge |c|\varepsilon^{\beta}$ for some $\beta < 1$ when $c \ne 0$), there is $\kappa > 0$ such that whenever $\sigma_1^2 + \sigma_2^2 \le (\varepsilon^{1/4}\delta)^2/\log(\sqrt\varepsilon/\delta)$,

$$1 - \lambda_0 \le \exp\Big\{-\kappa\,\frac{(\varepsilon^{1/4}\delta)^2}{\sigma_1^2 + \sigma_2^2}\Big\}, \qquad \mathbb{E}_{\mu_0}[N] \ge C(\mu_0)\exp\Big\{\kappa\,\frac{(\varepsilon^{1/4}\delta)^2}{\sigma_1^2+\sigma_2^2}\Big\}$$

for any initial distribution $\mu_0$ on $\mathcal{F}$, where $C(\mu_0) = \mu_0(\mathcal F^+)$ is the probability that the incoming path, distributed by $\mu_0$ on $\mathcal F$, starts above the separatrix. So spikes are exponentially rare.

## Expansion

Near the fold the dynamics reduces to a canonical slow–fast system in which a spike occurs when noise pushes a trajectory across the separatrix during one rotation. The escape probability per turn is Gaussian in the distance to the separatrix divided by the noise accumulated over one turn, giving large-deviation behavior for weak noise. Interspike intervals of excitable neurons are therefore long sequences of subthreshold oscillations with nearly exponential length statistics.

## Sources

- Nils Berglund and Damien Landon, "Mixed-mode oscillations and interspike interval statistics in the stochastic FitzHugh–Nagumo model", Nonlinearity 25 (2012), 2303–2335, <https://doi.org/10.1088/0951-7715/25/8/2303>; numbering as in arXiv:1105.1278: weak-noise Theorem (Section 4).

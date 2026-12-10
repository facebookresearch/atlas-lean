# Asymptotically geometric SAO count in the stochastic FitzHugh–Nagumo model

This page concerns the stochastic FitzHugh–Nagumo model in the excitable regime, where a random number of small-amplitude oscillations (SAOs) separates consecutive spikes. It asks how the number of SAOs between two consecutive spikes is distributed when both noise intensities are positive.

**Model.** The stochastic FitzHugh–Nagumo equations for membrane potential $x$ and recovery variable $y$ are

$$dx_t = \frac{1}{\varepsilon}(x_t - x_t^3 + y_t)\,dt + \frac{\sigma_1}{\sqrt\varepsilon}\,dW^{(1)}_t, \qquad dy_t = (a - x_t - cy_t)\,dt + \sigma_2\,dW^{(2)}_t,$$

with real parameters $a$ and $c$, time-scale separation $\varepsilon \ll 1$, independent Wiener processes $W^{(1)}$ and $W^{(2)}$, and $\sigma_1, \sigma_2 > 0$. In the excitable regime the deterministic system has a stable focus (quiescence) near a fold, and spikes are large excursions. Between consecutive spikes the system performs small-amplitude oscillations (SAOs) around the focus, a mixed-mode pattern.

**Markov chain of SAOs.** Fix a curve $\mathcal{F}$ transverse to the oscillations. The successive crossings $R_0, R_1, \dots$ of $\mathcal{F}$ define a substochastic Markov kernel $K$ on $\mathcal{F}$. Here $K(x, A)$ is the probability that the path started at $x \in \mathcal{F}$ completes one SAO and returns to $\mathcal{F}$ in the set $A$. The process is killed when it spikes instead of completing an SAO. $N$ is the number of SAOs between two spikes, that is, the first $n \ge 1$ at which $R_n$ is killed, so $N = 1$ when the path spikes before it completes an SAO. For an initial distribution $\mu_0$ of $R_0$ on $\mathcal{F}$, $\mathbb{P}_{\mu_0}$ and $\mathbb{E}_{\mu_0}$ denote probability and expectation when $R_0$ is distributed by $\mu_0$. The *principal eigenvalue* $\lambda_0$ of $K$ is its maximal eigenvalue, which is real and simple. A *quasi-stationary distribution* of $K$ is a probability measure $\pi_0$ on $\mathcal{F}$ with $\pi_0 K = \lambda_0 \pi_0$.

**Theorem.** For any initial distribution $\mu_0$ on $\mathcal{F}$: $K$ has a quasi-stationary distribution $\pi_0$ with principal eigenvalue $\lambda_0 = \lambda_0(\varepsilon, a, c, \sigma_1, \sigma_2) < 1$; $N$ is almost surely finite; and

$$\lim_{n\to\infty}\mathbb{P}_{\mu_0}(N = n + 1 \mid N > n) = 1 - \lambda_0,$$

with $\mathbb{E}_{\mu_0}[r^N] < \infty$ for $r < 1/\lambda_0$, so all moments of $N$ are finite.

## Expansion

Each rotation is a Markov step with a small escape probability, so the SAO count is the killing time of a substochastic chain, and Perron–Frobenius theory for positive kernels makes it asymptotically geometric with parameter $1 - \lambda_0$.

## Sources

- Nils Berglund and Damien Landon, "Mixed-mode oscillations and interspike interval statistics in the stochastic FitzHugh–Nagumo model", Nonlinearity 25 (2012), 2303–2335, <https://doi.org/10.1088/0951-7715/25/8/2303>; numbering as in arXiv:1105.1278: Theorem on general properties of $N$ (Section 3).

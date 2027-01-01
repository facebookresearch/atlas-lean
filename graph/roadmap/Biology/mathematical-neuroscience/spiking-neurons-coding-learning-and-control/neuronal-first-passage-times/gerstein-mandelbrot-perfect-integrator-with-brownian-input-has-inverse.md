# Moments and renewal property of the perfect-integrator interspike intervals

Gerstein and Mandelbrot (1964) model the membrane state between spikes as a diffusion with unit diffusion coefficient (increment variance $2T$ over time $T$) and constant drift, started at distance $z_0 > 0$ from an absorbing threshold and reset to that distance after each spike. Write $\mu$ for the drift velocity toward the threshold. The interspike interval $T$ is the first-passage time to the threshold, whose law on $(0, \infty)$ is the inverse-Gaussian first-passage density of the Gerstein–Mandelbrot interspike-interval law (with drift $c = \mu$). This is the opposite sign convention to the source: its equation (9), with the threshold at the origin and the start at $z_0 > 0$, has exponent $-(z_0 + cT)^2/(4T)$, so drift toward the threshold corresponds there to $c = -\mu$. For $\mu \ge 0$, with the state reset to distance $z_0$ after each hit, the strong Markov property makes successive interspike intervals independent, identically distributed and almost surely finite, so the spike train is a renewal process (the source states independence for the model with drift). For $\mu < 0$ the threshold is reached only with probability $e^{\mu z_0} < 1$, so the spike train is not an ordinary renewal process with finite intervals. For $\mu = 0$ the interval is almost surely finite but has infinite mean (the source says it has no population moments of any order); precisely, $E[T^\alpha] < \infty$ exactly for $\alpha < \tfrac12$, so the interval has no finite moment of order $\ge \tfrac12$. For $\mu > 0$ the interval is almost surely finite with mean $E[T] = z_0/\mu$, the mean of the inverse-Gaussian first-passage law of Brownian motion with positive drift to a fixed level (Tomar and Kostal 2021, Section 3.3, Eqs. (37)–(38); Jayalath and Chhikara 2022, Section 1).

## Depends on

- [Gerstein–Mandelbrot interspike-interval law](../../inverse-gaussian-interspike-interval-law/measure-first-passage-time-mem-icc.md)
- [Inverse Gaussian first-passage density](../../inverse-gaussian-interspike-interval-law/isi-density.md)

## Expansion

1. Specify the random walk of elementary excitatory and inhibitory inputs, its diffusion limit with drift, the absorbing threshold, and the reset at each spike. For drift $\mu\ge0$ toward the threshold, use the strong Markov property at each first passage and the reset to distance $z_0$ to show that successive intervals are almost surely finite, independent and have the same law. For $\mu<0$, show that the threshold is reached with probability $e^{\mu z_0}<1$.
2. At zero drift, specialize the first-passage density to Gerstein and Mandelbrot's Eq. (6), $z_0(4\pi)^{-1/2}t^{-3/2}\exp(-z_0^2/(4t))$ for $t>0$. Show that the exponential factor makes the moment integral finite near zero for every real $\alpha$, and that the tail behaves like a positive constant times $t^{\alpha-3/2}$, giving convergence at infinity exactly when $\alpha<\tfrac12$.
3. For drift $\mu>0$ toward the threshold, match the first-passage density to the inverse-Gaussian mean identity by taking $a=z_0/\mu$ and $b=2/(z_0\mu)$.

## Proof depends on

- [Mean of an inverse-Gaussian interspike interval](inverse-gaussian-interval-mean.md)

## Sources

- G. L. Gerstein and B. Mandelbrot, Random walk models for the spike activity of a single neuron, Biophys. J. 4 (1964), 41–68, equations (6) and (9). <https://doi.org/10.1016/S0006-3495(64)86768-0>
- J. L. Folks and R. S. Chhikara, The inverse Gaussian distribution and its statistical application: a review, J. Roy. Statist. Soc. Ser. B 40 (1978), 263–289.
- R. Tomar and L. Kostal, Variability and randomness of the instantaneous firing rate, Front. Comput. Neurosci. 15 (2021), 620410, Section 3.3, Eqs. (37)–(38). <https://doi.org/10.3389/fncom.2021.620410>
- K. P. Jayalath and R. S. Chhikara, Survival analysis for the inverse Gaussian distribution with the Gibbs sampler, J. Appl. Stat. 49 (2022), 656–675, Section 1. <https://doi.org/10.1080/02664763.2020.1828314>

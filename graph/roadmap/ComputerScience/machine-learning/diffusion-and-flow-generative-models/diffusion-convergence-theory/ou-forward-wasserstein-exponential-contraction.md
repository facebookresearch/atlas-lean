# Exponential Wasserstein-2 contraction of the Ornstein–Uhlenbeck semigroup

Synchronous coupling of the forward Ornstein–Uhlenbeck process $dX_t = -X_t\, dt + \sqrt{2}\, dW_t$ proves the exact contraction $W_2(p P_t, q P_t) \le e^{-t} W_2(p, q)$ for all $p, q \in \mathcal{P}_2(\mathbb{R}^d)$.

Let $d \ge 1$, let $p, q \in \mathcal{P}_2(\mathbb{R}^d)$ be probability measures with finite second moments, and for $t \ge 0$ let $p P_t$ and $q P_t$ denote the marginal laws at time $t$ of the forward Ornstein–Uhlenbeck process $dX_t = -X_t\, dt + \sqrt{2}\, dW_t$, namely the law of $e^{-t} X_0 + \sqrt{1 - e^{-2t}} Z$ with $Z \sim \mathcal{N}(0, I_d)$ independent of $X_0$.

Then for every $t \ge 0$,

$$
W_2(p P_t, q P_t) \le e^{-t} W_2(p, q).
$$

In particular, taking $q = \gamma^d = \mathcal{N}(0, I_d)$ (the unique invariant measure, $\gamma^d P_t = \gamma^d$), the forward OU process mixes exponentially to the standard Gaussian in Wasserstein-2 distance:

$$
W_2(p P_t, \gamma^d) \le e^{-t} W_2(p, \gamma^d) \le e^{-t} \sqrt{\mathbb{E}_{X \sim p}[\|X\|_2^2] + d}.
$$

The proof couples $(X_0, Y_0) \sim \pi$ optimally for $W_2(p, q)$ and drives both trajectories with the same independent standard Gaussian $Z$:

$$
X_t - Y_t = e^{-t} (X_0 - Y_0),
$$

so $W_2(p P_t, q P_t)^2$ is at most $\mathbb{E}[\|X_t - Y_t\|_2^2] = e^{-2t} W_2(p, q)^2$.

## Depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)

## Proof depends on

- [Wasserstein distance of order $p$](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein.md)
- [Triangle inequality for the Wasserstein distance](../../../../MeasureTheory/optimal-transport/wasserstein-distances/wasserstein-distance/wasserstein-triangle.md)
- [Forward Ornstein–Uhlenbeck marginal](../sampling-guarantees-for-score-based-diffusion-mo/ou-marginal.md)

## Sources

- D. Bakry, I. Gentil, and M. Ledoux, *Analysis and Geometry of Markov Diffusion Operators*, Grundlehren der mathematischen Wissenschaften 348, Springer (2014), Section 1.16 and Chapter 9 (Ornstein–Uhlenbeck contraction). <https://doi.org/10.1007/978-3-319-00227-9>

# Stationary pair for a two-state flashing ratchet

Let $L,\gamma,D,\omega_{12},\omega_{21}$ be positive real numbers. Here $L$ is the period, $\gamma$ the friction and $\omega_{ij}$ the constant rate from state $i$ to state $j$. Both states have diffusivity $D=k_B T/\gamma$, where $k_B$ is Boltzmann's constant and $T$ is the absolute temperature. The load is zero. The potential in state 1 is an $L$-periodic $C^2$ function $U:\mathbb R\to\mathbb R$; in state 2 it is zero.

A **classical stationary pair** consists of two nonnegative, $L$-periodic $C^2$ functions $P_1,P_2:\mathbb R\to\mathbb R$. They are joint densities of position and state, so the normalization is

$$
\int_0^L \bigl(P_1(x)+P_2(x)\bigr)\,dx=1.
$$

With primes denoting spatial derivatives, set

$$
J_1=-\frac{U'}{\gamma}P_1-DP_1',\qquad J_2=-DP_2'.
$$

The pair must satisfy the following balance equations at every real $x$:

$$
J_1'(x)=\omega_{21}P_2(x)-\omega_{12}P_1(x),\qquad
J_2'(x)=\omega_{12}P_1(x)-\omega_{21}P_2(x).
$$

The total probability current is $J_1+J_2$. No value is prescribed for it or for either component current.

## Depends on

- [Probability current](probability-current.md) for each time-independent density at zero load.
- [Continuous differentiability on a set](../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) on the whole real line.
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md) for the mass of the pair.

## Proof depends on

None.

## Sources

- X. Xu and Y. Zhang, [*Motility and Energetics of Randomly Flashing Ratchets*](https://arxiv.org/abs/2002.12796v1), *Journal of Statistical Mechanics: Theory and Experiment* (2021), 033503. See §II, Eqs. (1)–(4) and the normalization after (3), with two states, $F_1=F_2=0$ and $U_2=0$; see also Fig. 1 for the diffusivity convention. The $C^2$ convention specifies classical solutions of (4), not a regularity conclusion.
- J. C. Latorre, P. R. Kramer and G. A. Pavliotis, [*Numerical Methods for Computing Effective Transport Properties of Flashing Brownian Motors*](https://arxiv.org/abs/1301.4301v2), *Journal of Computational Physics* 257 (2014), 57–82, Eq. (4) and pp. 17–18, Eqs. (31)–(33) with the discrete-state convention following (33b), for the stationary equation with an autonomous modulation of the potential.
- P. Reimann, [*Brownian motors: noisy transport far from equilibrium*](https://arxiv.org/abs/cond-mat/0010237v2), *Physics Reports* 361 (2002), §3.3, Eq. (3.23) and the on-off case on p. 38; §4.3.1, Eqs. (4.12)–(4.13) for equal switching rates. Reimann uses $\eta$ for friction.

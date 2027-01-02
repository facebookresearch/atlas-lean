# Total current and mean force in a flashing ratchet

Fix positive period $L$, friction $\gamma$, diffusivity $D$ and constant rates $\omega_{12},\omega_{21}>0$. Let $U:\mathbb R\to\mathbb R$ be $C^2$ and $L$-periodic. Let $(P_1,P_2)$ be any classical stationary pair at zero load for potentials $U$ and $0$, with total mass one per period. Write $J_1=-U'P_1/\gamma-DP_1'$ and $J_2=-DP_2'$ for its currents.

For every $x\in\mathbb R$ the sum has the same value:

$$
J_1(x)+J_2(x)=-\frac{1}{L\gamma}\int_0^L U'(y)P_1(y)\,dy.
$$

The force is weighted by the joint density $P_1$, not by a density normalized conditionally on being in state 1.

## Depends on

- [Stationary pair for a two-state flashing ratchet](flashing-ratchet-stationary-pair.md)
- [Oriented interval integral](../../../MeasureTheory/integration/interval-circle-and-periodic-integrals/oriented-interval-integral.md)

## Proof depends on

- [Zero derivative on an interval gives a constant](../../../Analysis/real-functions/differential-calculus/smooth-functions-and-higher-derivatives/functions-with-zero-fourth-derivative-on-an-inte/eq-of-deriv-eq-zero-on-ioo.md) for the sum of the currents on $[0,L]$.
- [The derivative of a periodic function is periodic](../../../Analysis/special-functions/elliptic-functions/steps-towards-the-argument-principle-for-ellipti/deriv.md) for the derivatives in the currents.
- [Integral of a derivative on an ordered interval](../../../Analysis/real-functions/integration/integral-of-a-derivative-on-an-ordered-interval.md) for the diffusive terms over one period.

## Sources

- X. Xu and Y. Zhang, [*Motility and Energetics of Randomly Flashing Ratchets*](https://arxiv.org/abs/2002.12796v1), *Journal of Statistical Mechanics: Theory and Experiment* (2021), 033503. See §II, (1)–(4), and §III, (7) and the sentence following Fig. 1, pp. 2–3. Their velocity is $L$ times the total probability current. Here both loads vanish and only the first state has a force term.
- J. C. Latorre, P. R. Kramer and G. A. Pavliotis, [*Numerical Methods for Computing Effective Transport Properties of Flashing Brownian Motors*](https://arxiv.org/abs/1301.4301v2), *Journal of Computational Physics* 257 (2014), 57–82. See (33a)–(33b) and the discrete-state convention on p. 18, then (34)–(36) on pp. 18–19 for the constant flux and periodic integration argument in unit-period coordinates.

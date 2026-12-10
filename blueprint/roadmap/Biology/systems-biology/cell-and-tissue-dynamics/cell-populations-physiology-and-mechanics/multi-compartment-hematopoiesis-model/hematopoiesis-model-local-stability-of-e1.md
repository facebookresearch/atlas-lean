# Hematopoiesis model: local stability of E1

This page concerns the semi-trivial steady state, with no stem cells but positive progenitor and mature cell counts, of a three-compartment model of white blood cell production with feedback from the mature cells. It asks for which self-renewal fractions this state is locally asymptotically stable or unstable.

**Model.** Let $u_1, u_2, u_3 \ge 0$ be the numbers of stem, progenitor and mature white blood cells. Stage $i \in \{1,2\}$ proliferates at rate $p_i > 0$ with maximal self-renewal fraction $a_i \in (0,1)$, mature cells die at rate $d_3 > 0$, and self-renewal is down-regulated by the feedback signal $1/(1 + k u_3)$, $k > 0$:

$$\frac{du_1}{dt} = \Big(\frac{2a_1}{1 + k u_3} - 1\Big) p_1 u_1,$$

$$\frac{du_2}{dt} = \Big(\frac{2a_2}{1 + k u_3} - 1\Big) p_2 u_2 + 2\Big(1 - \frac{a_1}{1 + k u_3}\Big) p_1 u_1,$$

$$\frac{du_3}{dt} = 2\Big(1 - \frac{a_2}{1 + k u_3}\Big) p_2 u_2 - d_3 u_3.$$

When $a_2 > \tfrac12$, the semi-trivial steady state is $E_1 = \big(0, \tfrac{d_3}{p_2}\bar u_3^1, \bar u_3^1\big)$ with $\bar u_3^1 = (2a_2 - 1)/k$. A steady state is locally asymptotically stable if solutions that start near it stay near it and converge to it. It is unstable if it is not stable.

**Proposition.** Let $a_2 > \tfrac12$ and consider $E_1 = \big(0, \tfrac{d_3}{p_2}\bar u_3^1, \bar u_3^1\big)$; it is locally asymptotically stable if $a_1 < a_2$ and unstable if $a_1 > a_2$.

## Depends on

- [Hematopoiesis model: nonnegative steady states](hematopoiesis-model-nonnegative-steady-states.md)

## Proof depends on

- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)
- [Lyapunov's indirect method, instability](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/exists-unstable-of-has-fderiv-at.md)

## Sources

- F. Knauer, T. Stiehl and A. Marciniak-Czochra, "Oscillations in a white blood cell production model with multiple differentiation stages", arXiv:1812.02017 (2018), Proposition 3(ii), <https://doi.org/10.48550/arXiv.1812.02017>.

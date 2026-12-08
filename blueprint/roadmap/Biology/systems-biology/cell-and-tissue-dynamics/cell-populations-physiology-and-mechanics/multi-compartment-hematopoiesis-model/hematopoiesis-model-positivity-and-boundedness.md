# Hematopoiesis model: positivity and boundedness

This page concerns solutions of a three-compartment model of white blood cell production, in which stem, progenitor and mature cells are regulated by feedback from the mature cells. It asks whether solutions with positive initial data stay positive and stay in a bounded region for large times.

**Model.** Let $u_1, u_2, u_3 \ge 0$ be the numbers of stem, progenitor and mature white blood cells. Stage $i \in \{1,2\}$ proliferates at rate $p_i > 0$ with maximal self-renewal fraction $a_i \in (0,1)$, mature cells die at rate $d_3 > 0$, and self-renewal is down-regulated by the feedback signal $1/(1 + k u_3)$, $k > 0$:

$$\frac{du_1}{dt} = \Big(\frac{2a_1}{1 + k u_3} - 1\Big) p_1 u_1,$$

$$\frac{du_2}{dt} = \Big(\frac{2a_2}{1 + k u_3} - 1\Big) p_2 u_2 + 2\Big(1 - \frac{a_1}{1 + k u_3}\Big) p_1 u_1,$$

$$\frac{du_3}{dt} = 2\Big(1 - \frac{a_2}{1 + k u_3}\Big) p_2 u_2 - d_3 u_3.$$

Positive initial data means $u_1(0), u_2(0), u_3(0) > 0$. The open first octant is the set of points $(u_1, u_2, u_3)$ with $u_1, u_2, u_3 > 0$.

**Theorem.** Solutions with positive initial data stay in the open first octant and eventually enter a compact set independent of the initial data.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Knauer, T. Stiehl and A. Marciniak-Czochra, "Oscillations in a white blood cell production model with multiple differentiation stages", arXiv:1812.02017 (2018), Theorem 1, <https://doi.org/10.48550/arXiv.1812.02017>.

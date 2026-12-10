# Hematopoiesis model: nonnegative steady states

This page lists the steady states with nonnegative components of a three-compartment model of white blood cell production, in which stem, progenitor and mature cells are regulated by feedback from the mature cells. It also gives the parameter conditions under which each of these states exists.

**Model.** Let $u_1, u_2, u_3 \ge 0$ be the numbers of stem, progenitor and mature white blood cells. Stage $i \in \{1,2\}$ proliferates at rate $p_i > 0$ with maximal self-renewal fraction $a_i \in (0,1)$, mature cells die at rate $d_3 > 0$, and self-renewal is down-regulated by the feedback signal $1/(1 + k u_3)$, $k > 0$:

$$\frac{du_1}{dt} = \Big(\frac{2a_1}{1 + k u_3} - 1\Big) p_1 u_1,$$

$$\frac{du_2}{dt} = \Big(\frac{2a_2}{1 + k u_3} - 1\Big) p_2 u_2 + 2\Big(1 - \frac{a_1}{1 + k u_3}\Big) p_1 u_1,$$

$$\frac{du_3}{dt} = 2\Big(1 - \frac{a_2}{1 + k u_3}\Big) p_2 u_2 - d_3 u_3.$$

A steady state is a point where all three right-hand sides vanish. It is nonnegative if all its components are $\ge 0$.

**Proposition.** The nonnegative steady states are: $E_0 = (0,0,0)$, for all parameters; $E_1 = \big(0, \tfrac{d_3}{p_2}\bar u_3^1, \bar u_3^1\big)$ with $\bar u_3^1 = (2a_2 - 1)/k$, which exists with positive components iff $a_2 > \tfrac12$; and the positive state $E_2 = (\bar u_1, \bar u_2, \bar u_3)$ with $\bar u_3 = (2a_1 - 1)/k$, $\bar u_2 = d_3 \, \bar u_3 / \big((2 - a_2/a_1)\, p_2\big)$ and $\bar u_1 = (1 - a_2/a_1)(p_2/p_1)\, \bar u_2$, which exists iff $a_1 > \tfrac12$ and $a_2 < a_1$.

## Expansion

At a steady state with $u_1 > 0$ the first equation forces $1 + k u_3 = 2a_1$, which fixes $\bar u_3$; the remaining two equations are then linear in $u_1, u_2$.

## Depends on

None.

## Proof depends on

None.

## Sources

- F. Knauer, T. Stiehl and A. Marciniak-Czochra, "Oscillations in a white blood cell production model with multiple differentiation stages", arXiv:1812.02017 (2018), Proposition 2, <https://doi.org/10.48550/arXiv.1812.02017>.

# Hematopoiesis model: E2 existence and stability

This page concerns the positive steady state of a three-compartment model of white blood cell production, in which stem, progenitor and mature cells are regulated by feedback from the mature cells. It asks exactly when that state exists and is linearly stable, and what then holds for the other steady states.

**Model.** Let $u_1, u_2, u_3 \ge 0$ be the numbers of stem, progenitor and mature white blood cells. Stage $i \in \{1,2\}$ proliferates at rate $p_i > 0$ with maximal self-renewal fraction $a_i \in (0,1)$, mature cells die at rate $d_3 > 0$, and self-renewal is down-regulated by the feedback signal $1/(1 + k u_3)$, $k > 0$:

$$\frac{du_1}{dt} = \Big(\frac{2a_1}{1 + k u_3} - 1\Big) p_1 u_1,$$

$$\frac{du_2}{dt} = \Big(\frac{2a_2}{1 + k u_3} - 1\Big) p_2 u_2 + 2\Big(1 - \frac{a_1}{1 + k u_3}\Big) p_1 u_1,$$

$$\frac{du_3}{dt} = 2\Big(1 - \frac{a_2}{1 + k u_3}\Big) p_2 u_2 - d_3 u_3.$$

A nonnegative steady state is a point with all components $\ge 0$ where all three right-hand sides vanish. The positive state is $E_2 = (\bar u_1, \bar u_2, \bar u_3)$ with

$$\bar u_3 = \frac{2a_1 - 1}{k}, \qquad \bar u_2 = \frac{d_3 \, \bar u_3}{(2 - a_2/a_1)\, p_2}, \qquad \bar u_1 = \Big(1 - \frac{a_2}{a_1}\Big) \frac{p_2}{p_1} \bar u_2,$$

and "$E_2$ exists" means that this point is a steady state with positive components. For $a_1 > \tfrac12$ and $a_2 < a_1$ set

$$\beta = 1 - \frac{a_2}{a_1}\Big(1 - \frac{1}{2a_1}\Big)\frac{1}{2 - a_2/a_1}, \qquad \gamma = \frac{1}{2a_1}\,\frac{1}{1 - \frac{1}{2a_1}} + \frac{a_2}{a_1}\,\frac{1}{(2 - a_2/a_1)(1 - a_2/a_1)},$$

$$p_2^* = \frac{p_1}{1 - a_2/a_1}\Big[\frac{1}{\gamma} - \beta \frac{d_3}{p_1}\Big].$$

The Jacobian of the model at a steady state is the $3 \times 3$ matrix of the partial derivatives of the three right-hand sides with respect to $u_1, u_2, u_3$, evaluated at that state. On this page, a steady state is called locally asymptotically stable if every eigenvalue of its Jacobian has negative real part. It is called unstable if at least one eigenvalue of its Jacobian has positive real part.

**Theorem.** $E_2$ exists and is locally asymptotically stable iff $a_1 > \tfrac12$, $a_1 > a_2$ and $p_2 > p_2^*$, and in that case every other nonnegative steady state is unstable.

## Depends on

- [Hematopoiesis model: nonnegative steady states](hematopoiesis-model-nonnegative-steady-states.md)
- [Hematopoiesis model: local stability of E0](hematopoiesis-model-local-stability-of-e0.md)
- [Hematopoiesis model: local stability of E1](hematopoiesis-model-local-stability-of-e1.md)
- [Hematopoiesis model: stability threshold of E2](hematopoiesis-model-stability-threshold-of-e2.md)

## Proof depends on

- [Routh–Hurwitz criterion for cubic polynomials](../../../../../Analysis/control-theory/feedback-stability-and-classical-design/routh-hurwitz-criterion-for-cubic-polynomials.md)

## Sources

- F. Knauer, T. Stiehl and A. Marciniak-Czochra, "Oscillations in a white blood cell production model with multiple differentiation stages", arXiv:1812.02017 (2018), Corollary 6, <https://doi.org/10.48550/arXiv.1812.02017>.

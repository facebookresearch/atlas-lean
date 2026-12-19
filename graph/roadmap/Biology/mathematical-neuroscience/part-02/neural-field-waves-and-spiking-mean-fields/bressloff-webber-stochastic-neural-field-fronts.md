# Bressloff-Webber diffusive wandering of fronts in stochastic neural fields

With weak multiplicative spatiotemporal noise, a travelling front of a neural field splits into a renormalized profile moving at a shifted speed and a position that wanders diffusively, with an explicit diffusion coefficient of order of the noise intensity.

Let $dU = \big[-U + \int_{\mathbb{R}} w(x - y) F(U(y,t)) dy\big] dt + \sqrt{\varepsilon}\, g(U)\, dW(x,t)$ with an even integrable kernel $w$, smooth sigmoid $F$, smooth $g$, spatially correlated Wiener process $W$ with correlation function $C$, Stratonovich interpretation and $0 < \varepsilon \ll 1$, and assume the deterministic field has a bistable front $U_0(x - c_0 t)$ with simple zero eigenvalue and adjoint null vector $\mathcal V$.

**Theorem (Bressloff and Webber, 2012).** Under the hypotheses above, to leading order in $\varepsilon$ the solution is $U(x,t) = U_\varepsilon(x - c_\varepsilon t - \Delta(t)) + O(\sqrt{\varepsilon})$, where $U_\varepsilon$ is the front of the Stratonovich-corrected deterministic equation with speed $c_\varepsilon = c_0 + O(\varepsilon)$, and the wandering $\Delta(t)$ is a Brownian motion with

$$
\langle \Delta(t)^2 \rangle = 2 D(\varepsilon)\, t, \qquad D(\varepsilon) = \frac{\varepsilon}{2}\, \frac{\int\!\!\int \mathcal V(x) \mathcal V(y)\, g(U_\varepsilon(x))\, g(U_\varepsilon(y))\, C(x - y)\, dx\, dy}{\big(\int \mathcal V(x)\, U_\varepsilon'(x)\, dx\big)^2} ,
$$

valid on time scales $t = O(\varepsilon^{-1})$; for pulled fronts into an unstable state the noise instead selects a finite speed.

## Depends on

None.

## Proof depends on

- [Existence and uniqueness of the bistable front](../../travelling-fronts-in-bistable-neural-fields/exists-unique-travelling-front.md)
- [Goldstone shift mode, perturbation drift, and Brownian diffusion on a ring attractor](../../neural-fields-rate-networks-and-oscillators/neural-circuits-dynamics-and-computation/continuous-ring-attractors/ring-attractor-goldstone-shift-mode-and-drift.md)
- [Itô's formula](../../../../Probability/stochastic-calculus/it-s-formula/ito-formula.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Stochastic neural field with multiplicative noise and its Stratonovich drift correction.
2. Decomposition into a renormalized front and a wandering position by projection onto the adjoint null vector.
3. Effective speed shift and the front diffusion coefficient.

## Sources

- [P. C. Bressloff and M. A. Webber, *Front propagation in stochastic neural fields*, SIAM J. Appl. Dyn. Syst. 11 (2012), 708-740](https://doi.org/10.1137/110851031)

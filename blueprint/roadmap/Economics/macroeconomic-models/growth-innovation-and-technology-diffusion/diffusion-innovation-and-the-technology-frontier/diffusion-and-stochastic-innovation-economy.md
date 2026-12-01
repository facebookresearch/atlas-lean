# Diffusion and stochastic-innovation economy

Time is continuous. A unit measure of firms produce output equal to productivity $Z$ and are of innovation type
$i \in \{\ell, h\}$; $\Phi_i(t, Z)$ is the measure of type-$i$ firms with productivity below $Z$, $\Phi = \Phi_\ell + \Phi_h$, with support
$[M(t), \bar Z(t)]$, $M(0) > 0$; $\bar Z(t)$ is the technology frontier. Type-$h$ firms' productivity grows at rate $\gamma \ge 0$ and
type-$\ell$ firms' does not; types switch $\ell \to h$ at rate $\lambda_\ell > 0$ and $h \to \ell$ at rate $\lambda_h > 0$. A firm may adopt:
pay $\zeta M(t)$, $\zeta > 0$, and draw a new productivity from $\Phi(t, \cdot)$, becoming type $\ell$. Any firm jumps to the
frontier at rate $\eta > 0$, becoming type $\ell$. Firms discount at $r$; they are owned by a representative consumer with log utility and
discount rate $\rho > 0$, whose Euler equation $\dot c/c = r - \rho$ gives $r = \rho + g$ on a balanced growth path, where consumption grows at the rate $g$.

Value functions satisfy

$$rV_\ell = Z + \lambda_\ell(V_h - V_\ell) + \eta(V_\ell(\bar Z) - V_\ell) + \partial_tV_\ell$$

and

$$rV_h = Z + \gamma Z\partial_ZV_h + \lambda_h(V_\ell - V_h) + \eta(V_\ell(\bar Z) - V_h) + \partial_tV_h;$$

adoption follows a common
threshold $M(t)$ with value matching $V_i(t, M(t)) = \int_{M(t)}^{\bar Z(t)}V_\ell(t, Z)\,d\Phi(t, Z) - \zeta M(t)$, and the distributions
follow the Kolmogorov forward equations of the source (adopters re-enter type $\ell$ according to $\Phi$, leapfroggers at $\bar Z$).
A *recursive competitive equilibrium* consists of initial distributions, adoption thresholds, value functions, interest rates
and distributions such that thresholds are optimal given rates and distributions, rates are consistent with the consumer,
and distributions obey the laws of motion. A *balanced growth path* is such an equilibrium in which aggregate output
$Y(t) = \mathbb{E}_t[Z]$ grows at a constant rate and the normalized distributions $F_i(t, z) = \Phi_i(t, M(t)e^z)$ are stationary.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Benhabib, J. Perla and C. Tonetti, "Reconciling models of diffusion and innovation: a theory of the productivity distribution and technology frontier", *Econometrica* 89(5):2261–2301, 2021, <https://doi.org/10.3982/ECTA15020>, Section 2.1–2.2: equations (1)–(11), Definitions 1 and 2.

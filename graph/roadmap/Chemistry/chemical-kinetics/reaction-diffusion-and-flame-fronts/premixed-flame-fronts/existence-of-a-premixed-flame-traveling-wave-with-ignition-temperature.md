# Existence and uniqueness of a premixed flame traveling wave with an ignition temperature

This node covers the traveling-wave problem of the one-dimensional premixed flame with unit Lewis number. Let
$f : [0, 1] \to [0, \infty)$ be Lipschitz with $f = 0$ on $[0, \theta_i]$ for some ignition temperature $\theta_i \in (0, 1)$, $f > 0$ on
$(\theta_i, 1)$ and $f(1) = 0$. Then there are exactly one speed $c > 0$ and, up to translation, exactly one profile $\theta \in C^2(\mathbb{R})$
with

$$\theta'' + c\,\theta' + f(\theta) = 0, \qquad \theta(-\infty) = 1, \quad \theta(+\infty) = 0,$$

and this profile is strictly decreasing.

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md) for the $C^2$ profile.

## Proof depends on

- [Ignition profiles and positive phase-plane connections](profiles-and-positive-trajectories.md) for the correspondence up to translation.
- [Speed selection for the ignition trajectory](speed-selection-for-the-ignition-trajectory.md) for existence and uniqueness in the phase plane.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) and [generalized Gronwall inequality](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/generalized-gronwall-inequality.md) for bounds on the derivative over intervals of fixed length.
- [Barbălat's lemma for a convergent function with uniformly continuous derivative](../../../../Analysis/control-theory/optimal-robust-and-adaptive-control/adaptive-control/tendsto-zero-of-has-deriv-at-of-uniform.md) for the derivative limits at the two ends.
- [Global existence and uniqueness for globally Lipschitz ODEs](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/maximal-solutions-and-global-existence/ode-global-exists-of-global-lipschitz.md) for excluding contact with an equilibrium at a finite wave coordinate.

## Related topics

- [Scalar reduction of a premixed flame at unit Lewis number](unit-lewis-number-reduction.md) gives the model behind the profile equation.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §§1–2, (1.1)–(1.4), Definition 2.1 and the correspondence at (2.1), and §4, Theorem 4.1, with $p=2$, $d=1$ and $h=0$. Their profile convention explicitly requires the flux to tend to zero at both end states. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.
- Ya. B. Zeldovich, G. I. Barenblatt, V. B. Librovich and G. M. Makhviladze, *The Mathematical Theory of Combustion and Explosions*, Plenum, 1985 (not read; unverified).
- J. M. Roquejoffre and D. Terman, The asymptotic stability of a traveling wave solution arising from a combustion model, *Nonlinear Analysis* 22 (1994) 1263-1282 (not read; unverified).

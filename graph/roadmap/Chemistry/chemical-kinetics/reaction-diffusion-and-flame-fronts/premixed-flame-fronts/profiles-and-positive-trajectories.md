# Ignition profiles and positive phase-plane connections

Let $f$ be an [ignition reaction](ignition-reaction.md) and fix $c>0$. Consider profiles
$U:\mathbb R\to[0,1]$ with $U(-\infty)=1$ and $U(+\infty)=0$. Use the following solution conditions:

- $U$ is continuous, and on $I_U=\{\xi:0<U(\xi)<1\}$ it is continuously differentiable and solves
  $U''+cU'+f(U)=0$ pointwise.
- The flux $U'$ is continuous on $\mathbb R$ and tends to zero as $U$ tends to either $0$ or $1$.

Such a profile is strictly decreasing on $I_U$. These profiles, identified when one is a translate
$\xi\mapsto U(\xi+b)$ of the other for some $b\in\mathbb R$, are in one-to-one correspondence with
[positive connections](squared-slope-trajectories.md) at speed $c$. The correspondence is given by

$$
y(U(\xi))=\bigl(U'(\xi)\bigr)^2\qquad(\xi\in I_U).
$$

## Depends on

- [Ignition reaction](ignition-reaction.md)
- [Squared-slope trajectories for an ignition front](squared-slope-trajectories.md)
- [Continuous differentiability on a set](../../../../Analysis/calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)

## Proof depends on

- [Picard–Lindelöf theorem](../../../../Analysis/ordinary-differential-equations/existence-and-uniqueness-of-solutions/picard-iteration/picard-lindelof-theorem.md) for uniqueness at a stationary state.
- [Mean value theorem](../../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md) for monotonicity.
- [Intermediate value theorem](../../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) for the range of the profile.
- [Inverse function theorem](../../../../Analysis/calculus-in-normed-spaces/inverse-function-theorem.md) and [derivative of a composition](../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/composition.md) for the change of variable.
- [Derivative of an interval integral at the upper endpoint](../../../../Analysis/real-functions/integration/derivative-of-an-interval-integral-at-the-upper-endpoint.md) for recovering the wave coordinate.

## Sources

- P. Drábek, S. Jung, E. Ko and M. Zahradníková, [*Traveling waves for combustion reaction-diffusion-convection equations: the full range of wave speeds*](https://arxiv.org/pdf/2606.00638v1), §1, (1.2)–(1.4), and §2, Definition 2.1, the monotonicity statement and change of variable on p. 2, and the correspondence following (2.1) on p. 3, with $p=2$, $d=1$ and $h=0$. Accepted for Applied Mathematics Letters: [Elsevier's Crossref record](https://api.crossref.org/works/10.1016/j.aml.2026.110146), registered September 19, 2026, read December 21, 2026, assigns volume 185 (2027), article 110146.

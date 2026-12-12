# Exact angular-velocity path integration by antisymmetric derivative coupling on a ring

Adding an antisymmetric spatial derivative term proportional to angular velocity to a symmetric ring attractor's recurrent kernel translates any stationary bump rigidly around the circle at a speed strictly linear in the velocity input without distorting bump shape.

**Theorem.** Let $\bar{u}(\theta)$ be a $C^1$ stationary bump solution of the symmetric voltage-form ring neural field

$$
\tau\,\partial_t u(\theta, t) = -u(\theta, t) + (J * f(u))(\theta, t) + I_0,
$$

where $J \in C^1(\mathbb{S}^1)$ is even and $J * g$ denotes circular convolution on $\mathbb{S}^1$ with normalized measure $d\theta'/(2\pi)$. For any continuous scalar angular-velocity input $\gamma(t) \in \mathbb{R}$, replace $J$ by the time-varying asymmetric kernel

$$
J_\gamma(\phi, t) = J(\phi) + \gamma(t)\, J'(\phi).
$$

Then the rigidly translated bump $u(\theta, t) = \bar{u}(\theta - \theta_0(t))$ with phase obeying

$$
\dot{\theta}_0(t) = -\frac{\gamma(t)}{\tau}
$$

is an exact solution of the driven ring equation for all $t \ge 0$ (equivalently, $\theta_0(t) = \theta_0(0) - \tau^{-1}\int_0^t \gamma(s)\, ds$ integrates the angular velocity exactly without shape distortion).

**Derivation.** Using $\bar{u}(\phi) = (J * f(\bar{u}))(\phi) + I_0$ and differentiating the convolution identity gives $\bar{u}'(\phi) = (J' * f(\bar{u}))(\phi)$. Evaluating the left-hand side on $u(\theta, t) = \bar{u}(\phi)$ (where $\phi = \theta - \theta_0(t)$) gives $\tau\partial_t u = -\tau\dot{\theta}_0(t)\bar{u}'(\phi)$, while the right-hand side evaluates to

$$
-\bar{u}(\phi) + (J * f(\bar{u}))(\phi) + I_0 + \gamma(t)(J' * f(\bar{u}))(\phi) = \gamma(t)\,\bar{u}'(\phi).
$$

Matching coefficients of $\bar{u}'$ yields $\dot{\theta}_0(t) = -\gamma(t)/\tau$ identically for all $\gamma(t)$ (not merely small $\gamma$).

## Depends on

- [Goldstone shift mode, perturbation drift, and Brownian diffusion on a ring attractor](ring-attractor-goldstone-shift-mode-and-drift.md)

## Proof depends on

- [Goldstone shift mode, perturbation drift, and Brownian diffusion on a ring attractor](ring-attractor-goldstone-shift-mode-and-drift.md)

## Sources

- K. Zhang, "Representation of spatial orientation by the intrinsic dynamics of the head-direction cell ensemble: a theory," *Journal of Neuroscience* 16(6) (1996), 2112–2126, Eqs. (7)–(10). <https://doi.org/10.1523/JNEUROSCI.16-06-02112.1996>
- X. Xie, R. H. R. Hahnloser, and H. S. Seung, "Double-ring network model of the head-direction system," *Physical Review E* 66(4) (2002), 041902. <https://doi.org/10.1103/PhysRevE.66.041902>

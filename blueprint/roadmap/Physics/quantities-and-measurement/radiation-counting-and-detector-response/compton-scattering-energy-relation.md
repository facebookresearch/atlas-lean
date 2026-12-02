# Compton scattering energy relation

A photon of energy $E$ scattered through angle $\theta$ by a free electron at rest leaves with energy $E' = E/(1 + (E/mc^2)(1 - \cos\theta))$; equivalently its wavelength grows by $(h/mc)(1 - \cos\theta)$.

Let $m > 0$ be the electron mass, $c > 0$ the speed of light and $h > 0$ Planck's constant. A photon with energy $E > 0$ and momentum of magnitude $E/c$ collides elastically with a free electron at rest; after the collision the photon has energy $E'$ and direction at angle $\theta \in [0, \pi]$ to the incident direction, and the electron has energy $\sqrt{(mc^2)^2 + c^2|p_e|^2}$ and momentum $p_e$. Conservation of total energy and total momentum is assumed.

**Theorem.** Under these hypotheses,

$$
E' = \frac{E}{1 + \dfrac{E}{mc^2}(1 - \cos\theta)},
\qquad
\frac{1}{E'} - \frac{1}{E} = \frac{1 - \cos\theta}{mc^2},
$$

and, with $\lambda = hc/E$ and $\lambda' = hc/E'$, the Compton shift is $\lambda' - \lambda = \frac{h}{mc}(1 - \cos\theta)$. The electron's kinetic energy is $T_e = E - E'$, which is $0$ at $\theta = 0$ and increases strictly with $\theta$ on $[0, \pi]$.

The relation is linear in $1 - \cos\theta$ in the variable $1/E'$, which is the form used to fit scattering data. The electron's binding energy is neglected (the target electron is taken free and at rest).

## Depends on

None.

## Proof depends on

None.

## Expansion

Write the electron's final energy from energy conservation, $E_e = E - E' + mc^2$, and its momentum from momentum conservation, $p_e = p - p'$, so $c^2|p_e|^2 = E^2 + E'^2 - 2EE'\cos\theta$. Substituting into $E_e^2 = (mc^2)^2 + c^2|p_e|^2$ and cancelling gives $mc^2(E - E') = EE'(1 - \cos\theta)$, which rearranges into each displayed form; strict monotonicity of $T_e$ follows since $E'$ decreases as $1 - \cos\theta$ increases.

## Sources

- MIT Department of Physics, *Compton Scattering* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp1/), Eq. (1) and Eq. (C4).
- A. H. Compton, *A quantum theory of the scattering of X-rays by light elements*, Physical Review 21(5), 483–502 (1923), [doi:10.1103/PhysRev.21.483](https://doi.org/10.1103/PhysRev.21.483).

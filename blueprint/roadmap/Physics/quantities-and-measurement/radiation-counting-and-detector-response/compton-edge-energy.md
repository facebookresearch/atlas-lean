# Compton edge energy

The largest kinetic energy a free electron at rest can receive from Compton scattering of a photon of energy $E$ is $E \cdot 2\varepsilon/(1 + 2\varepsilon)$ with $\varepsilon = E/mc^2$, reached in backscattering; it lies strictly below $E$ and above $E - mc^2/2$.

Let $m, c > 0$, $E > 0$ and $\varepsilon = E/(mc^2)$. By the [Compton scattering energy relation](compton-scattering-energy-relation.md), the electron's kinetic energy after scattering the photon through angle $\theta \in [0, \pi]$ is $T_e(\theta) = E - E/(1 + \varepsilon(1 - \cos\theta))$.

**Lemma.** The maximum of $T_e$ over $\theta \in [0, \pi]$ is attained only at $\theta = \pi$ and equals

$$
T_{\max} = \frac{2\varepsilon}{1 + 2\varepsilon}\, E,
$$

with the photon leaving with $E' = E/(1 + 2\varepsilon)$. Moreover $0 < T_{\max} < E$, and the gap between the full-energy peak and the edge is $E - T_{\max} = E/(1 + 2\varepsilon)$, which is less than $mc^2/2$ and increases strictly to $mc^2/2$ as $E \to \infty$.

In a detector spectrum the photopeak sits at $E$ (full absorption) and the Compton continuum of singly scattered photons ends at $T_{\max}$. For 662 keV photons and $mc^2 = 511$ keV the edge is near 478 keV.

## Depends on

- [Compton scattering energy relation](compton-scattering-energy-relation.md)

## Proof depends on

- [Compton scattering energy relation](compton-scattering-energy-relation.md)

## Expansion

$T_e$ increases strictly with $1 - \cos\theta \in [0, 2]$, so its maximum is at $\theta = \pi$, where $E' = E/(1 + 2\varepsilon)$ and $T_{\max} = E - E'$. The gap $E/(1 + 2\varepsilon) = mc^2 \varepsilon/(1 + 2\varepsilon)$ is increasing in $\varepsilon$ with limit $mc^2/2$.

## Sources

- MIT Department of Physics, *X-Ray Physics* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp31/): relation between photopeaks and Compton edges in measured spectra.
- MIT Department of Physics, *Compton Scattering* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp1/), Eq. (C4).

# Hamiltonian and primer vector for a variable-mass transfer

For the problem of maximizing final mass, fix an instant with position $r$,
velocity $v$ and mass $m>0$. Denote the corresponding costates by
$\lambda_r,\lambda_v\in\mathbb R^3$ and $\lambda_m\in\mathbb R$. In the
maximum convention the **primer vector** is the velocity costate $p=\lambda_v$.

Let $a$ denote the sum of the acceleration terms other than thrust at that instant.
With constant exhaust speed $c>0$, thrust magnitude $T$ and unit direction $u$,
the Hamiltonian as a function of the controls is

$$
H(T,u)=\lambda_r\cdot v+p\cdot\left(a+\frac{T}{m}u\right)-\lambda_m\frac{T}{c}.
$$

Write $H_0=\lambda_r\cdot v+p\cdot a$ for its thrust-independent part.

## Depends on

- [Bounded-thrust dynamics at constant exhaust speed](bounded-thrust-dynamics.md)
- [Pontryagin maximum principle for fixed-time optimal control](../../../../Physics/classical-mechanics/flight-and-spaceflight/convex-trajectory-optimization-and-guidance/pontryagin-maximum-principle-for-fixed-time-optimal-control.md)

## Sources

- L. Mascolo and L. Casalino, [*Optimal Escape from Sun-Earth and Earth-Moon L2 with Electric Propulsion*](https://iris.polito.it/retrieve/handle/11583/2960420/575291), Aerospace 9 (2022), article 186, §2, p. 3, (1)–(3), and §3, p. 5, first paragraph: final-mass objective, state and costates, both Hamiltonian expressions and the primer vector. Here $a$ abbreviates their gravitational and radiation-pressure accelerations, and $Tu$ denotes their thrust vector.
- F. Simeoni, L. Casalino, A. Zavoli and G. Colasurdo, [*Indirect Optimization of Satellite Deployment into a Highly Elliptic Orbit*](https://iris.polito.it/retrieve/handle/11583/2497460/56701/2497460.pdf), International Journal of Aerospace Engineering, 2012, article 152683, §3, p. 5, text following (15), (16) and (18), for the thrust-independent part and the velocity adjoint.
- J. J. Guzmán, L. M. Mailhe, C. Schiff, S. P. Hughes and D. C. Folta, [*Primer Vector Optimization: Survey of Theory, New Analysis and Applications*](https://ntrs.nasa.gov/api/citations/20030032208/downloads/20030032208.pdf), 53rd International Astronautical Congress, 2002, IAC-02-A.6.09, pp. 2–3, (1)–(2), (12)–(16) and the identification of $p$ before (18).

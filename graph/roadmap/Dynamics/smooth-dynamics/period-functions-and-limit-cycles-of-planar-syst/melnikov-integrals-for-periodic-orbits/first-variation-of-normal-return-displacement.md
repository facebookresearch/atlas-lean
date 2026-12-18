# First variation of the normal return displacement

For the autonomous perturbation $\dot x=f(x)+\varepsilon g(x,\varepsilon)$ let $a$ lie in an unperturbed period annulus. Let $M$ be the Melnikov integral and $\Delta(v,\varepsilon)$ the normal displacement on the line $x=a+vJf(a)$, with $J$ the positive quarter turn. At the unperturbed starting point,

$$
\partial_\varepsilon\Delta(0,0)=\|Jf(a)\|^2M(a).
$$

## Depends on

- [Period annulus of a planar system](period-annulus-of-a-planar-system.md)
- [Melnikov integral for an autonomous planar perturbation](melnikov-integral-for-an-autonomous-planar-perturbation.md)
- [Normal displacement after one return](normal-displacement-after-one-return.md)
- [Coordinate Derivative](../../../../Physics/classical-mechanics/hamiltonian-and-lagrangian-mechanics/coordinate-derivative.md)
- [The Euclidean plane](../../../low-dimensional-dynamics/poincar-bendixson-theorem/plane.md)

## Proof depends on

- [Transverse coefficient of the planar variational equation](transverse-coefficient-of-the-variational-equation.md)
- [Variation of constants for time-varying linear systems](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)
- [The derivative solves the variational equation](../../../../Analysis/ordinary-differential-equations/dependence-on-initial-data/has-deriv-at-fderiv-solutions-apply.md)
- [Transverse component of the variational solution after one period](transverse-component-of-the-variational-solution.md)
- [Epsilon-derivative of the return point](epsilon-derivative-of-the-return-point.md)

## Expansion

- Prove that on the normal section $\Sigma = \{a + v f^\perp(a) : v \in \mathbb{R}\}$, differentiating $\Delta(v, \varepsilon) = \langle P_\Sigma(a + v f^\perp(a), \varepsilon) - (a + v f^\perp(a)), f^\perp(a) \rangle$ with respect to $\varepsilon$ at $(v, \varepsilon) = (0, 0)$ via [Epsilon-derivative of the return point](epsilon-derivative-of-the-return-point.md) the $f(a)$-component drops out since $f(a) \cdot f^\perp(a) = 0$, leaving $\|Jf(a)\|^2 M(a)$ (stated without proof in Teschl, 2012, §12.4, (12.60)–(12.61), p. 326).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140, author's preliminary version, §12.4, pp. 325–326, (12.52)–(12.61), especially (12.61).
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=337), AMS Graduate Studies in Mathematics 140 (2012), author's preliminary version (PDF SHA-256 `362433156525216abf596c17ce843204510e96d57afa4284a37c7aa5a9ffc36e`), §12.4, pp. 325–326, (12.52)–(12.61).

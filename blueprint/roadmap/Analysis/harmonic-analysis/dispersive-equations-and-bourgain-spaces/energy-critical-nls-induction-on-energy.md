# Global well-posedness of radial 3D energy-critical NLS via induction on energy

Bourgain's induction-on-energy method proves that every spherically symmetric $\dot{H}^1(\mathbb{R}^3)$ initial datum for the 3D defocusing quintic NLS yields a unique global scattering solution with a priori $L^{10}_{t,x}$ control.

Consider the three-dimensional defocusing energy-critical nonlinear Schrödinger equation

$$i \partial_t u + \Delta u = |u|^4 u, \qquad u(0, \cdot) = u_0 \in \dot{H}^1(\mathbb{R}^3),$$

whose conserved energy (finite on $\dot{H}^1(\mathbb{R}^3)$ by the 3D Gagliardo–Nirenberg–Sobolev embedding) is

$$E(u) = \frac{1}{2} \int_{\mathbb{R}^3} |\nabla u(x)|^2\,dx + \frac{1}{6} \int_{\mathbb{R}^3} |u(x)|^6\,dx.$$

Assume that $u_0 \in \dot{H}^1(\mathbb{R}^3)$ is spherically symmetric (radial). Then the Cauchy problem admits a unique global solution $u \in C(\mathbb{R}; \dot{H}^1(\mathbb{R}^3))$ belonging to $L^{10}_{t,x}(\mathbb{R} \times \mathbb{R}^3)$ and satisfying an a priori spacetime bound

$$\|u\|_{L^{10}_{t,x}(\mathbb{R} \times \mathbb{R}^3)} \le C(E(u_0)) < \infty$$

depending only on $E(u_0)$, and $u$ scatters to free Schrödinger solutions as $t \to \pm \infty$: there exist unique $u_\pm \in \dot{H}^1(\mathbb{R}^3)$ such that $\|u(t) - e^{it\Delta} u_\pm\|_{\dot{H}^1(\mathbb{R}^3)} \to 0$ as $t \to \pm \infty$.

Because the $\dot{H}^1$ norm is invariant under the equation's scaling $u_\lambda(t, x) = \lambda^{1/2} u(\lambda^2 t, \lambda x)$, local well-posedness time depends on the profile of $u_0$ rather than its norm alone; Bourgain introduced induction on the energy level $E$ coupled with a spatially localized Morawetz inequality to rule out minimal-energy blowup solutions.

## Depends on

- [Gagliardo–Nirenberg–Sobolev inequality](../../function-spaces/gagliardo-nirenberg-inequality/gagliardo-nirenberg-sobolev-inequality.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality](../../function-spaces/gagliardo-nirenberg-inequality/gagliardo-nirenberg-sobolev-inequality.md)
- [Low-regularity well-posedness for nonlinear Schrödinger equations](low-regularity-nls-well-posedness.md)
- [Strichartz estimates for Schrödinger, wave, and Airy equations](schrodinger-wave-airy-strichartz-estimates.md)
- [Littlewood–Paley square function equivalence in $L^p$](../oscillatory-integrals-and-restriction/littlewood-paley-square-function-equivalence.md)

## Expansion

Break Bourgain's induction-on-energy proof into: (1) small-data global well-posedness and long-time stability/perturbation theory in $L^{10}_{t,x}$ for energy-critical NLS, (2) the radial spatially localized Lin–Strauss Morawetz inequality bounding $\int_I \int_{|x| \le R} |x|^{-1} |u|^6\,dx\,dt$, (3) frequency-localized energy concentration for a near-minimal-energy large-spacetime-norm solution, and (4) decoupling of the concentrated bubble from the remaining low-energy component to contradict minimality. A subsequent frontier node removes the radial hypothesis via the interaction Morawetz inequality of Colliander–Keel–Staffilani–Takaoka–Tao (2008).

## Remarks

The defocusing energy-critical global regularity contrasts sharply with supercritical defocusing blowup in high dimensions, recorded at [Stable finite-time blowup for arbitrarily large odd defocusing powers](../../partial-differential-equations/viscous-dispersive-and-kinetic-evolution/defocusing-schr-dinger-blowup/stable-finite-time-blowup.md).

## Sources

- J. Bourgain, *Global wellposedness of defocusing critical nonlinear Schrödinger equation in the radial case*, J. Amer. Math. Soc. 12(1) (1999), 145–171, [DOI: 10.1090/s0894-0347-99-00283-0](https://doi.org/10.1090/s0894-0347-99-00283-0).
- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb{R}^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767).

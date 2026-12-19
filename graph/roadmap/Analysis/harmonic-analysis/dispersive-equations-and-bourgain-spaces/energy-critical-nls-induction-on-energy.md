# Global well-posedness of radial 3D energy-critical NLS via induction on energy

Bourgain's induction-on-energy method proves that every spherically symmetric $\dot{H}^1(\mathbb{R}^3)$ initial datum for the 3D defocusing quintic NLS yields a unique global scattering solution with a priori $L^{10}_{t,x}$ control.

Consider the three-dimensional defocusing energy-critical nonlinear Schrödinger equation

$$i \partial_t u + \Delta u = |u|^4 u, \qquad u(0, \cdot) = u_0 \in \dot{H}^1(\mathbb{R}^3),$$

whose conserved energy (finite on $\dot{H}^1(\mathbb{R}^3)$ by the 3D Gagliardo–Nirenberg–Sobolev embedding) is

$$E(u) = \frac{1}{2} \int_{\mathbb{R}^3} |\nabla u(x)|^2\,dx + \frac{1}{6} \int_{\mathbb{R}^3} |u(x)|^6\,dx.$$

Assume that $u_0 \in \dot{H}^1(\mathbb{R}^3)$ is spherically symmetric (radial). Then the Cauchy problem admits a unique global solution $u \in C(\mathbb{R}; \dot{H}^1(\mathbb{R}^3))$ belonging to $L^{10}_{t,x}(\mathbb{R} \times \mathbb{R}^3)$ and satisfying an a priori spacetime bound

$$\|u\|_{L^{10}_{t,x}(\mathbb{R} \times \mathbb{R}^3)} \le C(E(u_0)) < \infty$$

depending only on $E(u_0)$, and $u$ scatters to free Schrödinger solutions as $t \to \pm \infty$: there exist unique $u_\pm \in \dot{H}^1(\mathbb{R}^3)$ such that $\|u(t) - e^{it\Delta} u_\pm\|_{\dot{H}^1(\mathbb{R}^3)} \to 0$ as $t \to \pm \infty$.

## Depends on

- [Gagliardo–Nirenberg–Sobolev inequality](../../function-spaces/gagliardo-nirenberg-inequality/gagliardo-nirenberg-sobolev-inequality.md)

## Proof depends on

- [Gagliardo–Nirenberg–Sobolev inequality](../../function-spaces/gagliardo-nirenberg-inequality/gagliardo-nirenberg-sobolev-inequality.md)
- [Low-regularity well-posedness for nonlinear Schrödinger equations](low-regularity-nls-well-posedness.md)
- [Strichartz estimates for Schrödinger and wave equations](schrodinger-wave-airy-strichartz-estimates.md)
- [Littlewood–Paley square function equivalence in $L^p$](../oscillatory-integrals-and-restriction/littlewood-paley-square-function-equivalence.md)
- [Long-time perturbation for the 3D energy-critical NLS](energy-critical-nls-long-time-perturbation.md)

## Expansion


The [long-time perturbation lemma](energy-critical-nls-long-time-perturbation.md) gives the stability estimate in $L^{10}_{t,x}$. The nonradial extension uses a [minimal-energy blowup setup](energy-critical-nls-minimal-energy-blowup-solution.md) in which [widely separated frequency components force a spacetime bound](energy-critical-nls-frequency-delocalization-bound.md), yielding [frequency localization at each time](energy-critical-nls-frequency-localization.md). These frequency-space steps do not replace Bourgain's spatial bubble argument. The radial proof also requires the small-data base case, the spatially localized Lin–Strauss Morawetz inequality, and the extraction, decoupling, and reinsertion of an isolated spatial bubble.

## Sources

- J. Bourgain, *Global wellposedness of defocusing critical nonlinear Schrödinger equation in the radial case*, J. Amer. Math. Soc. 12(1) (1999), 145–171, [DOI: 10.1090/s0894-0347-99-00283-0](https://doi.org/10.1090/s0894-0347-99-00283-0).
- J. Colliander, M. Keel, G. Staffilani, H. Takaoka, and T. Tao, *Global well-posedness and scattering for the energy-critical nonlinear Schrödinger equation in $\mathbb{R}^3$*, Ann. of Math. 167(3) (2008), 767–865, [DOI: 10.4007/annals.2008.167.767](https://doi.org/10.4007/annals.2008.167.767).

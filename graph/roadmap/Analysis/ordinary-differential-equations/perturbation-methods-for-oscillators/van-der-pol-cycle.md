# The van der Pol cycle at weak damping

For $\varepsilon>0$ consider the van der Pol equation

$$
x''-\varepsilon(1-x^2)x'+x=0.
$$

For all sufficiently small positive $\varepsilon$ there is a unique nonconstant periodic orbit in the $(x,x')$ plane, with uniqueness understood as equality of orbit images. It admits a periodic parametrization $t\mapsto(x_\varepsilon(t),x_\varepsilon'(t))$ by a solution on $\mathbb R$ such that

$$
x_\varepsilon'(0)=0,\qquad x_\varepsilon(0)>0,\qquad
\lim_{\varepsilon\downarrow0}x_\varepsilon(0)=2.
$$

## Depends on

- [Van der Pol equation in the phase plane](../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/van-der-pol-oscillator/equation-in-the-phase-plane.md)
- [Periodic orbit of an autonomous system](../stability-and-bifurcation/lyapunov-s-direct-method/is-periodic-orbit.md)
- [Derivative in one real variable](../../calculus-in-normed-spaces/frechet-derivatives/derivatives-of-functions-of-one-variable/a-derivative-vector-at-a-point.md)

## Proof depends on

- [Uniqueness of the periodic orbit in an odd damping system](../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/half-returns-in-an-odd-damping-system/uniqueness-and-attraction-from-nonzero-states.md)
- [Persistence of a periodic orbit at a transverse Melnikov zero](../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/persistence-at-a-transverse-melnikov-zero.md)
- [Return time to a transversal hypersurface](../../../Dynamics/smooth-dynamics/period-functions-and-limit-cycles-of-planar-syst/melnikov-integrals-for-periodic-orbits/return-time-to-a-transversal-hypersurface.md)
- [Orthonormality of the circle characters](../../harmonic-analysis/fourier-series/fourier-basis-of-the-circle/orthonormal.md)

## Sources

- John K. Hunter, [*Lecture Notes on Asymptotics*](https://www.math.ucdavis.edu/~hunter/asymptotics/ch6.pdf#page=6), University of California, Davis, Spring 2004, Chapter 5, §5.1.2, pp. 77–78 (phase convention and limiting positive amplitude).
- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=230), AMS Graduate Studies in Mathematics 140 (2012), author’s preliminary version, §7.2, Theorem 7.8 and (7.32), p. 219 (uniqueness); [§12.4, pp. 323–324, example at (12.42)](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=335) and Theorem 12.12, p. 327 (persistence at the simple zero).

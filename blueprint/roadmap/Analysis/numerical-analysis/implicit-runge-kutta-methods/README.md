# Implicit Runge–Kutta methods

Runge–Kutta methods whose Butcher matrix is not strictly lower triangular, and the linear stability theory that makes them the methods of choice for stiff problems. The stage equations of such a method form a nonlinear system; for a Lipschitz field and a small enough step it has exactly one solution. Applied to the test equation $y' = \lambda y$, every Runge–Kutta method multiplies the state by its stability function, a rational function of $h\lambda$, and A-stability and L-stability are properties of that function. Explicit methods have polynomial stability functions, so consistent explicit methods are never A-stable, while the Gauss collocation methods are A-stable and reach the optimal order $2s$. Embedded pairs supply the local error estimate on which step-size control rests.

- [Runge–Kutta method with a general Butcher tableau](runge-kutta-method.md)
- [Solvability of the Runge–Kutta stage equations](solvability-of-the-runge-kutta-stage-equations.md)
- [Runge–Kutta steps on the test equation multiply by a rational stability function](stability-function-of-a-runge-kutta-method.md)
- [A-stability and L-stability of a Runge–Kutta method](a-stability-and-l-stability-of-a-runge-kutta-method.md)
- [Consistent explicit Runge–Kutta methods are not A-stable](explicit-runge-kutta-methods-are-not-a-stable.md)
- [Order and A-stability of the Gauss–Legendre Runge–Kutta methods](gauss-legendre-runge-kutta-methods.md)
- [Embedded Runge–Kutta pairs and step-size prediction](embedded-runge-kutta-pairs-and-step-size-prediction.md)

## Related topics

- [Runge–Kutta methods](../runge-kutta-methods/README.md): explicit methods, their order conditions and the classical tableaux.
- [Absolute stability and A-stability](../linear-multistep-methods/absolute-stability-and-a-stability/README.md): the corresponding notions for linear multistep methods, including the backward differentiation formulas.
- [Euler method](../euler-method/README.md): the θ-method, whose implicit members are the one-stage implicit Euler and the two-stage trapezoidal methods.

## Sources

- D. Kressner, *Advanced Numerical Analysis*, lecture notes, EPFL, spring 2015, Chapter 3, "Implicit Runge–Kutta methods" (chapter dated 12 March 2015), Sections 3.1–3.4. <https://epfl.ch/labs/anchp/wp-content/uploads/2018/05/part2-1.pdf>
- T. A. Driscoll and R. J. Braun, *Fundamentals of Numerical Computation*, online edition, Section 6.5, "Adaptive Runge–Kutta", and Section 11.4, "Stiffness". <https://fncbook.com/adaptive-rk>, <https://fncbook.com/stiffness>

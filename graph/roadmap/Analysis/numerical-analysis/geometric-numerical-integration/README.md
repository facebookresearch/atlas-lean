# Geometric numerical integration

One-step methods that reproduce a structural property of the exact flow: time reversibility, symplecticity of Hamiltonian flows, or conservation of first integrals. The Störmer–Verlet (leapfrog) method is the basic example: it is symmetric, reversible and symplectic, it preserves linear first integrals and the quadratic ones of the form $v^{\mathsf T}(Cq + c)$, such as angular momentum, and it keeps the energy of a Hamiltonian system within $O(h^2)$ over very long times. Among Runge–Kutta methods, the algebraic condition $b_i a_{ij} + b_j a_{ji} = b_i b_j$ gives conservation of every quadratic invariant and symplecticity; the Gauss methods satisfy it.

- [Störmer–Verlet method](stormer-verlet-method.md)
- [Symmetry and reversibility of the Störmer–Verlet method](symmetry-and-reversibility-of-the-stormer-verlet-method.md)
- [Symplecticity of the Störmer–Verlet method](symplecticity-of-the-stormer-verlet-method.md)
- [First integrals preserved by the Störmer–Verlet method](first-integrals-preserved-by-the-stormer-verlet-method.md)
- [Runge–Kutta methods preserving quadratic invariants](runge-kutta-methods-preserving-quadratic-invariants.md)
- [Symplectic Runge–Kutta methods](symplectic-runge-kutta-methods.md)
- [Long-time energy conservation of the Störmer–Verlet method](long-time-energy-conservation-of-the-stormer-verlet-method.md)
- [Structure-preserving phase-field integrators](structure-preserving-phase-field-integrators/README.md)
- [Truncated modified equation of a one-step method](truncated-modified-equation.md)
- [Hamiltonian structure of truncated modified equations](hamiltonian-modified-equation.md)
- [One-step defect of the truncated modified Hamiltonian](modified-energy-one-step-defect.md)
- [Energy error from telescoping one-step defects](telescoping-modified-energy.md)

## Related topics

- [Implicit Runge–Kutta methods](../implicit-runge-kutta-methods/README.md): general Butcher tableaux and the Gauss methods.
- [Nonlinear stability of multistep methods](../linear-multistep-methods/nonlinear-stability/README.md): contractivity, another structural property of numerical solutions.

## Sources

- E. Hairer, C. Lubich and G. Wanner, Geometric numerical integration illustrated by the Störmer–Verlet method, *Acta Numerica* 12 (2003) 399–450, author version in the HAL open archive (hal-04957214v1), Sections 1–5. <https://hal.science/hal-04957214>
- D. Cohen, *Geometric numerical integration*, course summaries, summer semester 2012, summaries of Chapters 3 and 5. <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z3.pdf>, <https://www.math.chalmers.se/~cohend/Teach/GeoSS12/z5.pdf>

- [Staggered form of consecutive Verlet steps](staggered-leapfrog-eq-stormer-verlet.md)

- [Change from velocity to momentum](stormer-verlet-momentum-eq.md)

- [Momentum change for a positive definite mass matrix](stormer-verlet-momentum-eq-of-pos-def.md)

- [Momentum step with a singular mass](stormer-verlet-momentum-of-not-is-unit-d.md)

- [Position recurrence for two consecutive Verlet steps](stormer-verlet-position-recurrence.md)

- [Störmer recurrence along a numerical trajectory](stormer-verlet-trajectory-position-recur.md)

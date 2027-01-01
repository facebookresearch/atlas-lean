# Partitioned coupling schemes

The fluid and structure solvers exchange interface displacements and forces. The full solvers give the residual, while the reduced pressure problem supplies the fluid part of the approximate tangent.

- [Interface residual for implicit fluid–structure coupling](interface-residual.md)
- [Fixed-domain pressure model for fluid–structure coupling](reduced-pressure-model.md)
- [Discrete pressure increment with a fixed gauge](discrete-pressure-increment-operator.md)
- [Pressure load on a transported test trace](transported-interface-pressure-load.md)
- [Matrix-free action of the reduced interface tangent](matrix-free-interface-tangent.md)
- [Reduced-model quasi-Newton iteration for implicit fluid–structure coupling](quasi-newton-time-step.md)

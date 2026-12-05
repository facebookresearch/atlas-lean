# Partitioned coupling schemes

A partitioned scheme solves the fluid and the structure with separate solvers that exchange interface data. When the
structure is light compared with the added mass of the fluid, as in blood flow, simple exchanges of velocities and
stresses converge poorly. The page defines a quasi-Newton iteration for the implicit coupling whose approximate tangent
comes from a reduced fluid model that keeps the added-mass effect.

- [Reduced-model quasi-Newton iteration for implicit fluid–structure coupling](reduced-model-quasi-newton-iteration-for-fluid-structure-coupling.md)

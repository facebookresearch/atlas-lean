# Spatial inertia and rigid-body kinetic energy

A rigid body of positive mass with symmetric
positive-definite inertia in a body frame centered at its center of mass has symmetric
positive-definite spatial inertia `G = blkdiag(I, m I₃)`. For every angular-first twist
`V = (ω, v)`, its spatial momentum is `P = G V = (I ω, m v)`, and the translational-plus-rotational
kinetic-energy form is `½ ωᵀ I ω + ½ m ‖v‖₂² = ½ Vᵀ G V`.

At any time when the orientation and the centre-of-mass trajectory are differentiable, take the
body's angular velocity and centre-of-mass velocity in body coordinates; for this twist the common
value is the body's total kinetic energy. For the body's motion this is the existing total kinetic
energy `M.kineticEnergy t`, with `ω = M.bodyAngularVelocity t` and the center-of-mass velocity
converted to body components. Differentiability of the orientation and center-of-mass trajectory at
the evaluation time expresses the source's differentiable rigid motion. The squared Euclidean speed
is `v ⬝ᵥ v`. The six coordinates are indexed by `Fin 3 ⊕ Fin 3`, with angular coordinates first.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control*, Cambridge University Press, 2017, Section 8.2.2, Eqs. (8.32)–(8.34), <https://doi.org/10.1017/9781316661239>; R. M. Murray, Z. Li and S. S. Sastry, *A Mathematical Introduction to Robotic Manipulation*, CRC Press, 1994, Chapter 4, Section 4.2.2, pp. 160–164, <https://doi.org/10.1201/9781315136370>.

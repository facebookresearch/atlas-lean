# Rotor inertia reflected through a rigid gear

A gear multiplies the rotor speed relative to the load. Because kinetic energy depends on speed squared, the inertia the load sees from the rotor grows with the square of the gear ratio.

## Model

Consider a fixed-axis motor rotor of axial inertia $J_m>0$ and a rigid output load of axial inertia $J_l>0$. Neglect the transmission's own inertia and impose an ideal no-slip constraint at fixed signed ratio $G\ne0$: the motor and output speeds obey $\omega_m=G\omega_l$, including at rest. The equivalent inertia **in the output coordinate** is

$$
J_{\mathrm{out}}=J_l+G^2J_m.
$$

For viscous drags $b_m,b_l\ge0$, the same substitutions into the dissipated power $b_m\omega_m^2+b_l\omega_l^2$ give $b_l+G^2b_m$ on the output and $b_m+b_l/G^2$ on the motor.

This means the total kinetic energy is $J_{\mathrm{out}}\omega_l^2/2$ for every admissible velocity, including rest. It is not the rotor's moment of inertia about a different spatial axis.

**Derivation.** Add the two rotational kinetic energies and substitute the speed constraint. The sign of $G$ affects direction, not stored energy. Expressing the very same energy in the motor coordinate instead gives $J_m+J_l/G^2$. For example, with $|G|=10$, $J_m=0.002$ and $J_l=0.1$ in $\mathrm{kg\,m^2}$, the output-coordinate inertia is $0.3\,\mathrm{kg\,m^2}$, not $0.102$. A compliant shaft has an independent deformation coordinate; the rigid constraint cannot be imposed on its two speeds.

## Depends on

- [Motor, rigid transmission and load](benchtop-positioning-stage-model.md), with a signed ratio here if the shaft axes are oriented differently.
- [No-slip kinematics of a gear train](../rigid-bodies-and-mechanisms/gear-trains-and-the-four-bar-linkage/is-no-slip.md). The ratio here is motor speed divided by load speed, the reciprocal of the downstream-to-upstream ratio for a motor driving the first shaft.

## Proof depends on

- [Rigid-transmission speed constraint](benchtop-positioning-stage-model.md)
- [Stored energy of a DC motor](../../electromagnetism-and-circuits/circuit-theory/energy-balance-of-a-dc-motor/motor-energy.md), for the rotational term $J\omega^2/2$.

## Sources

- K. M. Lynch and F. C. Park, *Modern Robotics: Mechanics, Planning, and Control* (Cambridge University Press, 2017), [§8.9, Actuation, Gearing, and Friction](https://modernrobotics.northwestern.edu/nu-gm-book-resource/8-9-actuation-gearing-and-friction/), apparent rotor inertia. The signed-ratio convention leaves its square unchanged.

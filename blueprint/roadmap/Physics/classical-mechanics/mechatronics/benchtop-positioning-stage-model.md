# Benchtop positioning stage with a geared DC motor and incremental encoder

A benchtop positioning stage is a rotary load driven through a rigid, lossless gear of constant ratio by a constant-field DC motor, with an incremental encoder on the motor shaft. This page fixes the variables, sign conventions, torques and armature equations used by the rest of the mechatronics pages.

## Setting and conventions

The motor rotor and the load (stage table plus anything rigidly attached) each rotate about a fixed axis. Time ranges over an interval $t\in[0,T)$ with $0<T\le\infty$. All quantities are in coherent SI units: angles in rad, angular velocities in rad/s, torques in N·m, voltage in V, current in A, resistance in Ω, inductance in H, inertia in kg·m², viscous coefficients in N·m·s/rad.

**Angles.** $\theta_m(t)\in\mathbb{R}$ is the motor angle and $\theta_L(t)\in\mathbb{R}$ is the load angle. Both are *unwrapped*: they are real numbers, not angles modulo $2\pi$. Write $\omega_m=\dot\theta_m$ and $\omega_L=\dot\theta_L$.

**Compatible zeros and orientations.** The positive direction of $\theta_L$ is chosen so that positive motor rotation drives positive load rotation, even if the physical gear reverses direction. The zeros of $\theta_m$ and $\theta_L$ are chosen so that $\theta_m=0$ exactly when $\theta_L=0$. All torques are counted positive in the positive direction of the shaft they act on, except the opposing load torque defined below.

## Definition

A *benchtop positioning stage model* consists of the following data and equations.

**Parameters.**

- Gear ratio $G>0$, constant.
- Motor rotor inertia $J_m>0$ and load inertia $J_L>0$. Any gear inertia is already lumped into these; the gear itself is massless.
- Viscous friction coefficients $b_m\ge 0$ (motor side) and $b_L\ge 0$ (load side).
- Armature resistance $R>0$ and armature inductance $L>0$.
- Motor constant $K>0$.
- Encoder decoded count spacing $\Delta>0$.

**Inputs.** Armature voltage $V(t)$ and opposing load torque $\tau_{\mathrm{ext}}(t)$, both piecewise continuous on $[0,T)$.

**1. Rigid lossless transmission.** The gear imposes the kinematic constraint

$$
\theta_m(t)=G\,\theta_L(t),\qquad \omega_m(t)=G\,\omega_L(t),\qquad t\in[0,T).
$$

Let $\tau_g(t)$ be the *motor gear-port torque*: the torque the motor shaft delivers into the gear, positive in the positive $\theta_m$ direction. For ideal gearing the virtual-work law holds for every compatible virtual angular displacement, including at rest: $\tau_g\,\delta\theta_m=\tau_{\rm out}\,\delta\theta_L$. Since $\delta\theta_m=G\,\delta\theta_L$, this gives

$$
\tau_{\mathrm{out}}(t)=G\,\tau_g(t).
$$

**2. Three distinct torques.** The model keeps three torques separate:

- $\tau_e(t)$ is the electromagnetic torque produced on the rotor by the armature current.
- $\tau_g(t)$ is the motor gear-port torque. By reaction, the gear exerts $-\tau_g$ on the rotor.
- $\tau_{\mathrm{ext}}(t)$ is the opposing load torque, applied to the load by its environment (for example a spring, a payload or a test fixture). It is counted positive when it acts in the *negative* $\theta_L$ direction.

**3. Rigid-body equations.**

$$
J_m\,\dot\omega_m(t)=\tau_e(t)-b_m\,\omega_m(t)-\tau_g(t),
$$

$$
J_L\,\dot\omega_L(t)=G\,\tau_g(t)-b_L\,\omega_L(t)-\tau_{\mathrm{ext}}(t).
$$

**4. Constant-field armature equations.** The field is constant: it comes from permanent magnets or a field current held fixed. Let $i(t)$ be the armature current and $e(t)$ the back EMF. Then

$$
L\,\frac{di}{dt}(t)+R\,i(t)=V(t)-e(t),
$$

$$
e(t)=K_b\,\omega_m(t),\qquad \tau_e(t)=K_t\,i(t).
$$

**Equal constants.** We assume $K_t=K_b=K$. For this reciprocal electromechanical model their numerical values agree in coherent SI units. This is the convention of the Michigan/CMU model.

**5. Encoder.** The incremental encoder measures the unwrapped motor angle $\theta_m$, not $\theta_L$. Its output is an integer count $n(t)\in\mathbb{Z}$, and the count changes by $\pm 1$ each time $\theta_m$ crosses one of a set of levels spaced exactly $\Delta$ apart. For a disk with $n_{\rm lines}\geq1$ physical lines per revolution and decoding factor $c\in\{1,2,4\}$, write $N=c\,n_{\rm lines}$ for **decoded counts per revolution**. For example, 1024 lines with four-edge quadrature decoding give 4096 counts, not 1024. The spacing is

$$
\Delta=\frac{2\pi}{N}\ \text{rad}.
$$

This page does not fix the quantization map from $\theta_m$ to $n$: floor, rounding, offset and the reference level of the count are conventions chosen on later pages.

**State and initial data.** The model state is $(\theta_m,\omega_m,i)$ with given initial values $\theta_m(0)$, $\omega_m(0)$, $i(0)$. The load variables then follow as $\theta_L=\theta_m/G$ and $\omega_L=\omega_m/G$. Since $G>0$, these divisions are always defined. The unknown $\tau_g$ is a constraint torque, determined by the two rigid-body equations together with the kinematic constraint.

At a jump in either input the differential balances are read on the adjacent open intervals, with current, shaft angle and speed continuous across the jump.

## Expansion

Statement prerequisites:

- [Armature voltage equation](../../electromagnetism-and-circuits/circuit-theory/energy-balance-of-a-dc-motor/motor-inductor-law-iff.md)
- [No-slip gear kinematics](../rigid-bodies-and-mechanisms/gear-trains-and-the-four-bar-linkage/is-no-slip.md)

Proof prerequisites:

None. This page defines the model.

## Sources

- Lynch and Park, *Modern Robotics* (2017), [§8.9, Actuation, Gearing, and Friction](https://modernrobotics.northwestern.edu/nu-gm-book-resource/8-9-actuation-gearing-and-friction/).
- Messner and Tilbury, [DC Motor Speed: System Modeling](https://ctms.engin.umich.edu/CTMS/index.php?example=MotorSpeed&section=SystemModeling), equations (3)–(7).
- Merry, van de Molengraft and Steinbuch, [“Velocity and Acceleration Estimation for Optical Incremental Encoders”](https://folk.ntnu.no/skoge/prost/proceedings/ifac2008/data/papers/2571.pdf) (2008), §2 (optical encoder model).

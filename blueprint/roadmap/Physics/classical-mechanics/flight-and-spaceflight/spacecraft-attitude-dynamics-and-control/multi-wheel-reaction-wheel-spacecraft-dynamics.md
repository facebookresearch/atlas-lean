# Three-dimensional spacecraft attitude dynamics with a multi-wheel reaction-wheel array

A rigid spacecraft equipped with $m \ge 3$ reaction wheels aligned along unit spin axes $a_1, \dots, a_m \in S^2$, subject to Newton–Euler angular momentum balance, obeys $J_s \dot\omega + \omega \times (J_s \omega + A_w h_w) = -A_w \tau_w + \tau_{\mathrm{ext}}$ with $\dot h_w = \tau_w$, conserving inertial total angular momentum when external torque vanishes.

Time ranges over $\mathbb{R}$, the body angular velocity $\omega$ is differentiable, and $h_w$ has derivative $\tau_w$ at every time. The orientation $R(t) \in SO(3)$ maps body-frame components to inertial-frame components and satisfies $\frac{d}{dt}(R(t)v) = R(t)(\omega(t) \times v)$ for every constant $v \in \mathbb{R}^3$.

Consider a rigid spacecraft bus carrying $m \ge 3$ axisymmetric reaction wheels whose spin axes are fixed in the spacecraft body frame along unit vectors $a_1, \dots, a_m \in S^2$, assembled as columns of the spin-axis distribution matrix $A_w = [a_1 \;\cdots\; a_m] \in \mathbb{R}^{3 \times m}$. Let $J_s \in \mathbb{R}^{3 \times 3}$ be the symmetric positive-definite spacecraft inertia tensor excluding the axial inertias $I_{w,i} > 0$ of the spinning rotors (so $J_s = J_{\mathrm{total}} - \sum_{i=1}^m I_{w,i} a_i a_i^\top \succ 0$), let $\omega \in \mathbb{R}^3$ be the spacecraft body angular velocity, and let $h_w = (h_{w,1}, \dots, h_{w,m})^\top \in \mathbb{R}^m$ be the vector of axial rotor angular momenta relative to inertial space ($h_{w,i} = I_{w,i}(a_i^\top \omega + \Omega_{w,i})$).

The **total body-frame angular momentum** of the spacecraft–wheel system is

$$
H_B = J_s \omega + A_w h_w \in \mathbb{R}^3.
$$

Denoting the internal motor reaction torque vector applied to the wheels by $\tau_w = \dot h_w \in \mathbb{R}^m$ and external disturbance/thruster torque in the body frame by $\tau_{\mathrm{ext}} \in \mathbb{R}^3$, Newton–Euler balance $\dot H_B + \omega \times H_B = \tau_{\mathrm{ext}}$ is equivalent, at every time, to the **coupled 3D reaction-wheel spacecraft equations**:

$$
J_s \dot\omega + \omega \times (J_s \omega + A_w h_w) = -A_w \tau_w + \tau_{\mathrm{ext}}, \qquad \dot h_w = \tau_w.
$$

The inertial angular momentum $H_{\mathcal{I}}(t) = R(t) H_B(t)$ satisfies the transport identity $\dot H_{\mathcal{I}} = R(\dot H_B + \omega \times H_B)$ at every time. When Newton–Euler balance holds and $\tau_{\mathrm{ext}} \equiv 0$, it satisfies $\dot H_{\mathcal{I}} = R(\dot H_B + \omega \times H_B) = 0$ and $H_{\mathcal{I}}(s) = H_{\mathcal{I}}(t)$ for every $s,t \in \mathbb{R}$, generalizing single-axis momentum exchange to full three-axis gyroscopic coupling: even when $\tau_w = 0$, nonzero stored wheel momentum $A_w h_w$ produces the gyroscopic bias torque $-\omega \times (A_w h_w)$.

At any time when the coupled spacecraft equation holds and $\tau_w = 0$, the bias contribution is expressed exactly by
$$
J_s \dot\omega + \omega \times (J_s \omega)
= \tau_{\mathrm{ext}} - \omega \times (A_w h_w).
$$

## Expansion

Statement prerequisites:

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [A positive definite inertia determines the angular acceleration](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/euler-solve-iff.md)
- [Without external torque, wheel and body exchange angular momentum](../spacecraft-attitude-and-reaction-wheels/wheel-momentum-exchange.md)

Proof prerequisites:

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Without external torque, wheel and body exchange angular momentum](../spacecraft-attitude-and-reaction-wheels/wheel-momentum-exchange.md)

## Sources

- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 3.3.5 (Spacecraft with internal moving parts and reaction wheels).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 4.3 (Rigid body with reaction wheels).

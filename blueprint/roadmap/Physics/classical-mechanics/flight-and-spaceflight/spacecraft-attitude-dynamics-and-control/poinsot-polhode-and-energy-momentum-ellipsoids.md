# Poinsot polhode and energy–momentum ellipsoids of a torque-free rigid body

For a torque-free rigid body with principal moments $0 < I_1 \le I_2 \le I_3$, the momentum polhode is defined as the intersection of the angular-momentum sphere $\|L\|^2 = L_0^2$ and the rotational kinetic-energy ellipsoid $L^\top I^{-1} L = 2T$ in body angular-momentum space. Here $\|L\|^2=L^\top L$ denotes the squared Euclidean magnitude.

Let a rigid body have principal inertia tensor $I = \operatorname{diag}(I_1, I_2, I_3)$ with $0 < I_1 \le I_2 \le I_3$, body-frame angular velocity $\omega = (\omega_1, \omega_2, \omega_3)^\top \in \mathbb{R}^3$, and body angular momentum $L = I\omega = (I_1\omega_1, I_2\omega_2, I_3\omega_3)^\top$. For the conservation assertion, the body frame is centered at the center of mass, and the rigid-body motion has a $C^2$ orientation on an open preconnected time domain. Along any solution of the torque-free Euler equations

$$
I\dot\omega + \omega \times (I\omega) = 0,
$$

both the rotational kinetic energy $T = \frac{1}{2}\omega^\top I\omega = \frac{1}{2}L^\top I^{-1} L \ge 0$ and the squared angular momentum magnitude $L_0^2 = \|L\|^2 = I_1^2\omega_1^2 + I_2^2\omega_2^2 + I_3^2\omega_3^2 \ge 0$ are constant. Constancy compares any two times in that domain.

For $T > 0$ and $L_0 > 0$, the **angular-momentum sphere** $\mathcal{S}(L_0)$ and **energy ellipsoid** $\mathcal{E}(T)$ in body angular-momentum space are

$$
\mathcal{S}(L_0) = \{L \in \mathbb{R}^3 : \|L\|^2 = L_0^2\}, \qquad \mathcal{E}(T) = \left\{L \in \mathbb{R}^3 : \frac{L_1^2}{I_1} + \frac{L_2^2}{I_2} + \frac{L_3^2}{I_3} = 2T\right\}.
$$

Their intersection $\mathcal{P}(L_0, T) = \mathcal{S}(L_0) \cap \mathcal{E}(T)$ is the **momentum polhode** (equivalently, its preimage under $I$ in $\omega$-space is the **Poinsot polhode**). In angular-velocity coordinates this preimage is

$$
\left\{\omega :
I_1^2\omega_1^2+I_2^2\omega_2^2+I_3^2\omega_3^2=L_0^2,\quad
I_1\omega_1^2+I_2\omega_2^2+I_3\omega_3^2=2T
\right\}.
$$

Nonemptiness of $\mathcal{P}(L_0, T)$ is equivalent to the sharp energy–momentum bounds

$$
\frac{L_0^2}{2 I_3} \le T \le \frac{L_0^2}{2 I_1},
$$

with equality on the left (respectively right), for a point $L\in\mathcal P(L_0,T)$, attained if and only if $L$ aligns with the major-inertia eigenspace $\ker(I - I_3\,\mathrm{Id}_3)$ (respectively minor-inertia eigenspace $\ker(I - I_1\,\mathrm{Id}_3)$). These eigenspace characterizations include repeated principal moments.

When $0 < I_1 < I_2 < I_3$, the critical energy level $T = L_0^2/(2 I_2)$ consists of two great circles in body angular-momentum space, whose preimages in angular-velocity space are separatrix ellipses. Writing

$$
a=\frac1{I_1}-\frac1{I_2},\qquad
b=\frac1{I_2}-\frac1{I_3},
$$

the two critical sections are

$$
\mathcal C_\pm=\{L\in\mathcal S(L_0):\sqrt a\,L_1=\pm\sqrt b\,L_3\}.
$$

Each is homeomorphic to a circle and has the parametrization

$$
L_\pm(\theta)=
\left(
L_0\sqrt{\frac b{a+b}}\cos\theta,\,
L_0\sin\theta,\,
\pm L_0\sqrt{\frac a{a+b}}\cos\theta
\right).
$$

The corresponding angular-velocity ellipse has coordinates $L_\pm(\theta)_i/I_i$. The two sections meet exactly at the intermediate-axis equilibria $L=\pm L_0e_2$, which are the only equilibria on the critical level. Every connected component remaining after these two points are removed is the image of a global torque-free momentum solution, with opposite intermediate-axis equilibria as its limits at the two infinite time ends.

The critical sections partition $\mathcal S(L_0)$ into four relatively open connected regions. With $E(L)=\frac12L^\top I^{-1}L$ and $T_c=L_0^2/(2I_2)$, these are

$$
\mathcal R_{\mathrm{minor},\pm}
=\{L\in\mathcal S(L_0):\pm L_1>0,\ E(L)>T_c\},
\qquad
\mathcal R_{\mathrm{major},\pm}
=\{L\in\mathcal S(L_0):\pm L_3>0,\ E(L)<T_c\}.
$$

They are pairwise disjoint and are exactly the connected components of the sphere minus the critical level. Their signed principal-axis centers $\pm L_0e_1$ and $\pm L_0e_3$ are equilibria.

For every other point in any one of these regions, the connected component of its momentum polhode is compact, remains in that region, and is homeomorphic to a circle encircling the corresponding minor or major axis. Encircling means that its projection onto the plane perpendicular to that axis meets each positive ray exactly once. A global torque-free solution through each such point exists; every global solution through it has that component as its image and is periodic with a positive period. Here global momentum solutions are defined for all real time and satisfy $\dot L=L\times(I^{-1}L)$.

## Expansion

Statement prerequisites:

- [The angular momentum balance law is equivalent to Euler's equations](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/deriv-com-angular-momentum-eq-iff-euler.md)
- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)

Proof prerequisites:

- [Torque-free motion conserves rotational energy and ‖L‖²](../../rigid-bodies-and-mechanisms/rigid-body-motion-angular-momentum-and-euler-s-e/torque-free-conserved.md)

## Background

- [Global existence of torque-free rigid-body attitude motion](../../../../Analysis/ordinary-differential-equations/mechanical-and-engineering-models/torque-free-rigid-body-motion/global-existence-of-torque-free-rigid-body-attitude-motion.md): global existence and invariance of torque-free solutions

## Sources

- V. I. Arnold, *Mathematical Methods of Classical Mechanics*, 2nd edition, Springer, 1989, [doi:10.1007/978-1-4757-2063-1](https://doi.org/10.1007/978-1-4757-2063-1), Chapter 6, Section 29 (Poinsot geometric description of rigid-body motion).
- F. L. Markley and J. L. Crassidis, *Fundamentals of Spacecraft Attitude Determination and Control*, Springer, 2014, [doi:10.1007/978-1-4939-0802-8](https://doi.org/10.1007/978-1-4939-0802-8), Section 3.3.3 (Polhode and energy–momentum ellipsoids).

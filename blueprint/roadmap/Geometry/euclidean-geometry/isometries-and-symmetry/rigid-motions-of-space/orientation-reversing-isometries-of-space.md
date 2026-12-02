# Orientation-reversing isometries of space

Let $f : \mathbb{R}^3 \to \mathbb{R}^3$ be an isometry whose linear part has negative determinant, so that $f(x) = Rx + p$ with $R$ orthogonal and $\det R = -1$. For a plane $\Pi$ let $\sigma_\Pi$ be the reflection in $\Pi$, and for a unit vector $u$ and $\theta \in \mathbb{R}$ let $\rho_{u,\theta}(y) = \cos\theta\, y + \sin\theta\, u \times y + (1 - \cos\theta)(u \cdot y)\, u$ be the rotation about $u$ by $\theta$. Then exactly one of the following holds.

1. $f$ is a glide reflection: $f = \tau_w \circ \sigma_\Pi$ for a plane $\Pi$ and a vector $w$ parallel to $\Pi$, where $\tau_w$ is the translation by $w$; this includes the reflections ($w = 0$). This happens exactly when $R$ is a reflection, that is, $\operatorname{tr} R = 1$.
2. $f$ is a rotatory reflection: there are a point $q$, a unit vector $u$ and an angle $\theta \in (0, \pi]$ with $f = \sigma_\Pi \circ \rho$, where $\Pi = q + u^\perp$ and $\rho(x) = q + \rho_{u,\theta}(x - q)$ is the rotation about the line $q + \mathbb{R}u$ perpendicular to $\Pi$; $\sigma_\Pi$ and $\rho$ commute and $q$ is the unique fixed point of $f$. The case $\theta = \pi$ is the point reflection $x \mapsto 2q - x$. This happens exactly when $\operatorname{tr} R \ne 1$.

Together with Chasles's screw theorem this classifies the isometries of $\mathbb{R}^3$: identity, translations, rotations, screw displacements, reflections, glide reflections, rotatory reflections and point reflections.

Writing $-R = \rho_{u,\varphi}$ gives $R = \sigma_{u^\perp} \circ \rho_{u,\varphi + \pi}$, with $\sigma_{u^\perp}$ the linear reflection in $u^\perp$. $R$ is a reflection exactly when $\varphi = \pi$; otherwise $1$ is not an eigenvalue of $R$, so $f$ has exactly one fixed point.

## Depends on

None. The reflections and rotations are defined in the statement.

## Proof depends on

- [Isometries of Euclidean space are affine](../isometries-of-euclidean-space/isometry-apply-eq-linear-apply-add-map-z.md): $f(x) = Rx + f(0)$.
- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md): $-R \in \mathrm{SO}(3)$ is a rotation $\rho_{u,\varphi}$.
- [Chasles's screw theorem](chasles-screw-theorem.md): the orientation-preserving half of the full isometry classification.

## Sources

- W. F. Hammond, *The Classification of Isometries of $\mathbb{R}^3$*, Math 331 course notes, University at Albany, April 2004: [part II](http://math.albany.edu/math/pers/hammond/course/mat331s2004/assgt/tg040414.pdf), the eigenvalues $\det R$ and $\cos\theta\pm i\sin\theta$; [part IV](http://math.albany.edu/math/pers/hammond/course/mat331s2004/assgt/tg040419.pdf), the two orientation-reversing classification theorems, their proofs, the commutation proposition and the fixed-point corollary; [part V](http://math.albany.edu/math/pers/hammond/course/mat331s2004/assgt/tg040421.pdf), the disjoint classification and fixed-point dimensions. The trace criterion is the sum of part II's eigenvalues, $\operatorname{tr}R=-1+2\cos\theta$.

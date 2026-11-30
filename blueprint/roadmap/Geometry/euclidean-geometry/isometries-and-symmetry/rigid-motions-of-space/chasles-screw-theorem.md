# Chasles's screw theorem

For a unit vector $u \in \mathbb{R}^3$ and $\theta \in \mathbb{R}$ let $\rho_{u,\theta}(y) = \cos\theta\, y + \sin\theta\, u \times y + (1 - \cos\theta)(u \cdot y)\, u$ be the rotation about $u$ by $\theta$. Let $f : \mathbb{R}^3 \to \mathbb{R}^3$ be an isometry whose linear part has positive determinant, so that $f(x) = Rx + p$ with $R \in \mathrm{SO}(3)$ and $p \in \mathbb{R}^3$. Then $f$ is a screw displacement: there are a point $q \in \mathbb{R}^3$, a unit vector $u$, an angle $\theta \in [0, \pi]$ and a real number $t$ such that

$$
f(x) = q + \rho_{u,\theta}(x - q) + t\,u \qquad \text{for all } x \in \mathbb{R}^3,
$$

a rotation about the line $q + \mathbb{R}u$ followed by a translation along that line; the two commute. If $R \ne I$, the axis $q + \mathbb{R}u$ is uniquely determined by $f$ and $\lvert t \rvert$ is the length of the component of $p$ along it. If $R = I$, $f$ is the translation by $p$, the case $\theta = 0$.

Pure rotations ($t = 0$) and pure translations ($\theta = 0$) are the special cases; when $R \ne I$, $f$ has a fixed point exactly when $t = 0$.

Write $R = \rho_{u,\theta}$ by Euler's rotation theorem and split $p$ into its components along $u$ and orthogonal to $u$; when $R \ne I$ the orthogonal component is $q - Rq$ for some $q$, because $I - R$ is invertible on the plane orthogonal to $u$.

## Depends on

- [Orientation-preserving isometry](../crystallographic-groups/is-orientation-preserving-isom.md): the hypothesis on $f$.

## Proof depends on

- [Isometries of Euclidean space are affine](../isometries-of-euclidean-space/isometry-apply-eq-linear-apply-add-map-z.md): $f(x) = Rx + f(0)$ with $R$ linear and orthogonal.
- [Rodrigues' formula and exponential coordinates of rotations](../../../../Physics/classical-mechanics/robot-kinematics/rodrigues-formula-and-exponential-coordinates-of-rotations.md): every $R \in \mathrm{SO}(3)$ is $\rho_{u,\theta}$ for a unit vector $u$ and $\theta \in [0, \pi]$ (Euler's rotation theorem).

## Sources

- Wikipedia, *Chasles' theorem (kinematics)*, revision 1368792923 (11 August 2026): the most general rigid displacement is a screw displacement, a rotation about an axis and a translation along it.
- Wikipedia, *Euclidean group*, revision 1371653962 (27 August 2026), table "Isometries of E(3)" and the statement that every element of $E^+(3)$ is a screw displacement.

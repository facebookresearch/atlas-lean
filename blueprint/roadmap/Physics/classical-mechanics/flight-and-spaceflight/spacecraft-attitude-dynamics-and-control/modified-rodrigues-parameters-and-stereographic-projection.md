# Modified Rodrigues parameters and stereographic projection from unit quaternions

The Modified Rodrigues Parameter (MRP) vector `$\sigma = q_v/(1 + q_0) \in \mathbb{R}^3$` maps unit quaternions `$q = (q_0, q_v) \in S^3 \setminus \{(-1, 0)\}$` bijectively onto `$\mathbb{R}^3$` by stereographic projection, providing a minimal three-parameter attitude representation regular for rotation angles `$|\phi| < 2\pi$`.

Let `$q = (q_0, q_v) \in S^3 \subset \mathbb{R} \times \mathbb{R}^3$` be a unit quaternion (`$q_0^2 + \|q_v\|^2 = 1$`) representing an active body-to-inertial rotation `$R(q) \in \mathrm{SO}(3)$` via `$v \mapsto q v q^\star$` on pure quaternions. Whenever `$q_0 \neq -1$`, the **Modified Rodrigues Parameter (MRP)** vector `$\sigma \in \mathbb{R}^3$` is defined by stereographic projection from the antipodal pole `$(-1, 0) \in S^3$`:

$$
\sigma = \frac{q_v}{1 + q_0}.
$$

This forward formula is also smooth on the set of all real quaternions with `$q_0 \neq -1$`.

In axis–angle form with principal unit axis `$\hat e \in S^2$` and rotation angle `$\phi \in (-2\pi, 2\pi)$` (where `$q_0 = \cos(\phi/2)$` and `$q_v = \hat e \sin(\phi/2)$`), this satisfies `$\sigma = \hat e \tan(\phi/4)$`.

The inverse stereographic projection `$\mathbb{R}^3 \to S^3 \setminus \{(-1, 0)\}$` is globally smooth without denominators vanishing:

$$
q_0(\sigma) = \frac{1 - \|\sigma\|^2}{1 + \|\sigma\|^2}, \qquad q_v(\sigma) = \frac{2\sigma}{1 + \|\sigma\|^2}.
$$

Substituting `$(q_0(\sigma), q_v(\sigma))$` into the quaternion rotation map `$R(q) = (q_0^2 - \|q_v\|^2)I_3 + 2 q_v q_v^\top + 2 q_0 [\![q_v]\!]_\times$` yields the rational active rotation matrix on `$\mathrm{SO}(3)$`:

$$
R(\sigma) = I_3 + \frac{8[\sigma]_\times^2 + 4(1 - \|\sigma\|^2)[\sigma]_\times}{(1 + \|\sigma\|^2)^2},
$$

where `$[\sigma]_\times v = \sigma \times v$` is the skew-symmetric cross-product matrix. The closed unit ball `$\|\sigma\| \le 1$` covers all rotations of principal angle `$|\phi| \le \pi$` (`$q_0 \ge 0$`), while the exterior `$\|\sigma\| > 1$` covers `$\pi < |\phi| < 2\pi$` (`$q_0 < 0$`), with the sole coordinate singularity at `$|\phi| = 2\pi$` (`$q_0 = -1$`).

For the endpoint singularity assertion, allow `$\phi \in [-2\pi, 2\pi]$` with the same unit-quaternion and unit-axis relations; in this range, `$q_0 = -1$` if and only if `$|\phi| = 2\pi$`.

## Expansion

Statement prerequisites:

- [Unit quaternions to SO(3)](../../../../Analysis/not-yet-classified/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix](../../../../Analysis/not-yet-classified/quaternion-rotation/rot-matrix.md)

Proof prerequisites:

- [Unit quaternions to SO(3)](../../../../Analysis/not-yet-classified/quaternion-rotation/unitary-hom-special-orthogonal-group.md)
- [Rot Matrix](../../../../Analysis/not-yet-classified/quaternion-rotation/rot-matrix.md)

## Sources

- M. D. Shuster, *A survey of attitude representations*, Journal of the Astronautical Sciences 41(4) (1993), 439–517, Section 3.3 (Modified Rodrigues parameters and stereographic projection).
- H. Schaub and J. L. Junkins, *Analytical Mechanics of Space Systems*, 4th edition, AIAA, 2018, [doi:10.2514/4.105210](https://doi.org/10.2514/4.105210), Section 3.8.1 (Modified Rodrigues parameter definition and DCM).

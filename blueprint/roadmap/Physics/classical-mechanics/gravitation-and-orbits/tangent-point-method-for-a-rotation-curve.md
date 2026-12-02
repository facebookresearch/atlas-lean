# Tangent-point method for a rotation curve

For a disk in circular rotation with angular speed decreasing outward, the largest line-of-sight velocity seen along an inner sight line comes from its tangent point at radius $R_0\sin l$, where the rotation speed is that maximum plus $V_0\sin l$.

Let a flat disk rotate about its centre with angular speed $\Omega(R)$ at radius $R$, where $\Omega : (0, \infty) \to \mathbb R$ is strictly decreasing, and let all matter move on circular orbits in the disk plane. An observer at radius $R_0 > 0$ moves with the local circular velocity $V_0 = \Omega(R_0)R_0$. A sight line in the plane at longitude $l \in (0, \pi/2)$, measured from the direction to the centre, reaches the point at distance $s \ge 0$, at radius $R(s) = \sqrt{R_0^2 + s^2 - 2R_0s\cos l}$. The line-of-sight velocity of that point relative to the observer is

$$
v(s) = \big(\Omega(R(s)) - \Omega(R_0)\big)R_0\sin l.
$$

**Theorem.** Under these hypotheses:

1. $R(s) \ge R_0\sin l$ for all $s \ge 0$, with equality only at the tangent point $s_t = R_0\cos l$;
2. $v$ attains its maximum over $s \ge 0$ only at $s_t$, and the maximum is the terminal velocity $v_t = (\Omega(R_0\sin l) - \Omega(R_0))R_0\sin l > 0$;
3. the circular speed $V(R) = \Omega(R)R$ at the tangent radius is

$$
V(R_0\sin l) = v_t + V_0\sin l.
$$

Sweeping $l$ over $(0, \pi/2)$ recovers $V$ on $(0, R_0)$ from the terminal velocities. The fourth quadrant, $l \in (-\pi/2, 0)$, is the mirror case with the most negative velocity and $|\sin l|$.

## Depends on

None.

## Proof depends on

None.

## Expansion

$R(s)^2 = (s - R_0\cos l)^2 + R_0^2\sin^2 l$ gives part 1. Since $\sin l > 0$ and $\Omega$ is strictly decreasing, $v(s)$ is a strictly decreasing function of $R(s)$, hence maximal exactly where $R(s)$ is minimal; positivity of $v_t$ is $\Omega(R_0\sin l) > \Omega(R_0)$. Part 3 multiplies out $\Omega(R_0\sin l)R_0\sin l$. The velocity formula itself is the projection of the relative circular velocity onto the sight line, which the source derives.

## Sources

- N. M. McClure-Griffiths and J. M. Dickey, *Milky Way kinematics: measurements at the subcentral point of the fourth quadrant*, arXiv preprint (2007), [arXiv:0708.0870v1](https://arxiv.org/abs/0708.0870v1), Eq. (1) and Section 4.3 (the rotation curve from terminal velocities).
- MIT Department of Physics, *21 cm Radio Astrophysics* (Junior Lab lab guide), MIT OpenCourseWare 8.13–8.14, Fall 2016–Spring 2017, [course resource](https://ocw.mit.edu/courses/8-13-14-experimental-physics-i-ii-junior-lab-fall-2016-spring-2017/resources/mit8_13-14f16-s17exp46/): Galactic rotation measured from the 21 cm hydrogen line.

# Helical motion of a charge in a uniform magnetic field

In a uniform magnetic field a charged particle keeps its speed and its velocity component along the field, and its perpendicular motion is uniform circular, so it moves on a helix of radius $|p_\perp|/(|q|\,|B|)$.

Let $q \ne 0$, $m > 0$, $c > 0$ and $B \in \mathbb R^3 \setminus \{0\}$ constant, $b = B/|B|$. Let $x \in C^2(\mathbb R; \mathbb R^3)$ with velocity $v = \dot x$, $|v| < c$, solve the relativistic Lorentz equation without electric field,

$$\frac{d}{dt}\big(\gamma m v\big) = q\, v \times B, \qquad \gamma = \big(1 - |v|^2/c^2\big)^{-1/2}.$$

Then $|v|$, $\gamma$ and $v\cdot b$ are constant, and with $\Omega = -\frac{q}{\gamma m} B$ the perpendicular velocity $v_\perp = v - (v\cdot b)b$ satisfies $\dot v_\perp = \Omega\times v_\perp$, so it rotates about $b$ with angular velocity vector $\Omega$. If $v_\perp \ne 0$, the trajectory is the circular helix

$$x(t) = x_c + (v\cdot b)\, t\, b + \text{(uniform circular motion about } x_c \text{ in the plane } \perp b \text{ with angular velocity } \Omega),$$

of radius $R = |p_\perp|/(|q|\,|B|)$, where $p_\perp = \gamma m v_\perp$, and angular frequency $|q|\,|B|/(\gamma m)$. A positive charge circles clockwise as seen looking against $B$ (from the side toward which $B$ points). If $v_\perp = 0$ the motion is uniform along $b$.

## Depends on

None.

## Proof depends on

None.

## Expansion

Dot the equation with $v$: since $v\cdot(v\times B) = 0$, $\frac{d}{dt}(\gamma m c^2) = 0$, so $\gamma$ and $|v|$ are constant, and the equation becomes $\dot v = \frac{q}{\gamma m} v\times B = \Omega\times v$, a linear equation with constant coefficients whose solutions rotate about $b$. Integrate once more; the radius is $|v_\perp|/|\Omega|$.

## Sources

- R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II, New Millennium Edition, Basic Books, 2010, Section 29-1, Eq. (29.1), and Section 29-2; free online edition, California Institute of Technology, [Chapter 29](https://www.feynmanlectures.caltech.edu/II_29.html).

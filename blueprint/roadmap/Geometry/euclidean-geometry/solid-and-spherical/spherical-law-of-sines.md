# Spherical law of sines

Write $x \cdot y$ for the dot product on $\mathbb{R}^3$. Let $u, v, w \in \mathbb{R}^3$ be linearly independent unit vectors, the vertices of a spherical triangle on the unit sphere. Its sides are $a, b, c \in (0, \pi)$ with $\cos a = v \cdot w$, $\cos b = u \cdot w$, $\cos c = u \cdot v$, and its angles $A, B, C \in (0, \pi)$ at $u, v, w$ are given by

$$
\cos A = \frac{(v - (v \cdot u)\,u) \cdot (w - (w \cdot u)\,u)}{\lVert v - (v \cdot u)\,u \rVert \, \lVert w - (w \cdot u)\,u \rVert}
$$

and cyclically for $B$ and $C$. Then

$$
\frac{\sin A}{\sin a} = \frac{\sin B}{\sin b} = \frac{\sin C}{\sin c} = \frac{\lvert \det(u, v, w) \rvert}{\sin a \, \sin b \, \sin c} .
$$

Linear independence makes the projections above nonzero and the angles lie strictly between $0$ and $\pi$.

By the spherical law of cosines, $\sin^2 A \, \sin^2 b \, \sin^2 c = 1 - \cos^2 a - \cos^2 b - \cos^2 c + 2\cos a \cos b \cos c$, which is the Gram determinant $\det(u, v, w)^2$ and is symmetric in the three vertices.

## Depends on

None. The sides and angles of the spherical triangle are defined in the statement.

## Proof depends on

- [Spherical law of cosines, general form](spherical-law-of-cosines/spherical-law-of-cosines-general.md): the cosine of each angle in terms of the sides.

## Sources

- Wikipedia, *Spherical trigonometry*, revision 1388600249 (29 November 2026), section "Sine rules": $\sin A / \sin a = \sin B / \sin b = \sin C / \sin c$, derived there from the cosine rule.

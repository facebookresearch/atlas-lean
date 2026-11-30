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

- MA334, National University of Ireland Galway, [Lecture 15](https://maths.nuigalway.ie/~mstudies/2018-19/ma334/uploads/L15.pdf), March 14, 2019, slides 4–6, "The Spherical Sine Rule": the ratio form and the symmetric squared expression derived from the cosine rule.
- I. Todhunter, [*Spherical Trigonometry, for the Use of Colleges and Schools*](https://archive.org/details/sphericaltrigono19770gut), 5th ed., Macmillan, London, 1886, Arts. 40–41 (pp. 20–21), for the common ratio $\sqrt{1-\cos^2a-\cos^2b-\cos^2c+2\cos a\cos b\cos c}/(\sin a\sin b\sin c)$; Art. 156 (pp. 124–125) identifies the numerator as the volume of the parallelepiped spanned by three unit vectors with mutual angles $a,b,c$, written here as $\lvert\det(u,v,w)\rvert$.

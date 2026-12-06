# Focus–directrix property of the ellipse

Let $F$ be a point of the Euclidean plane, let $\ell$ be a line at distance $p > 0$ from $F$, let $u$ be the unit vector perpendicular to $\ell$ pointing from $\ell$ towards $F$, and let $0 < e < 1$. Put

$$a = \frac{e p}{1 - e^2}, \qquad F' = F + \frac{2 e^2 p}{1 - e^2}\, u .$$

Then $|F F'| < 2a$ and

$$\{X : |XF| = e \cdot \operatorname{dist}(X, \ell)\} = \{X : |XF| + |XF'| = 2a\},$$

so the locus of points whose distance to $F$ is $e$ times their distance to $\ell$ is the ellipse with foci $F$, $F'$, major axis $2a$ and eccentricity $e = |FF'|/(2a)$. Conversely every ellipse with distinct foci arises so: for foci at distance $2c$ and major axis $2a > 2c > 0$, the directrix belonging to a focus is the line perpendicular to the major axis at distance $a^2/c$ from the center, on the side of that focus.

The excluded case $e = 1$ gives a parabola and $e > 1$ a hyperbola, both of its branches.

Proof sketch: in coordinates with $F'$ and $F$ on the first axis, symmetric about the origin, both conditions square to $x^2/a^2 + y^2/(a^2 - c^2) = 1$ with $c = ea$.

## Expansion

Statement prerequisites:

None among the pages; the statement uses only distances to a point and a line.

Proof prerequisites:

None among the pages; the proof sketch above is a computation.

## Sources

- *Ellipse*, Wikipedia, https://en.wikipedia.org/wiki/Ellipse, section "Eccentricity and the directrix property".
- *Conic section*, Wikipedia, https://en.wikipedia.org/wiki/Conic_section, section on the focus–directrix property.
- S. L. Loney, *The Elements of Coordinate Geometry*, Macmillan, 1905, Art. 196 (the conic of focus, directrix and eccentricity $e$: a parabola for $e = 1$, an ellipse for $e < 1$, a hyperbola for $e > 1$), Art. 247 (its equation $x^2/a^2 + y^2/b^2 = 1$ for $e < 1$, with the focus at distance $ae$ and the directrix at distance $a/e$ from the center), Art. 250 (the second focus and directrix), Art. 251 (the sum of the focal distances equals the major axis), Art. 252 (every point whose focal distances sum to the major axis lies on the curve) and Art. 299 (the difference of the focal distances on the hyperbola).

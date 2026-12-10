# Reflection property of the ellipse

Let $V$ be a complete real inner product space, let $F_1, F_2 \in V$ and let $a$ be a real number with $|F_1 F_2| < 2a$, and let $P$ be a point of $\mathcal{E} = \{X : |XF_1| + |XF_2| = 2a\}$. Then $P \ne F_1, F_2$; let $u_i = (F_i - P)/|F_i - P|$, so that $n = u_1 + u_2 \ne 0$, and let $w = \{P + z : \langle n, z \rangle = 0\}$ be the hyperplane through $P$ perpendicular to $n$. Then:

1. for every $\varepsilon > 0$, $|\langle n, Q - P \rangle| \le \varepsilon\,|Q - P|$ for every $Q \in \mathcal{E}$ close enough to $P$;
2. there is a map $\varphi$ from $n^\perp = \{z : \langle n, z \rangle = 0\}$ to $V$ with $\varphi(0) = P$, strictly differentiable at $0$ with derivative the inclusion of $n^\perp$ in $V$, such that $\varphi(z) \in \mathcal{E}$ for every $z$ close enough to $0$;
3. every $z \in n^\perp$ makes the same angle with $u_1$ as $-z$ does with $u_2$;
4. the reflection of $-u_1$ in $w$, that is $-u_1 - 2\,\frac{\langle -u_1, n \rangle}{|n|^2}\, n$, is $u_2$.

## Remarks

In the plane (Loney, Arts. 149 and 270 (a); Kedlaya, Section 11.3, Problem 1), $\mathcal{E}$ is an ellipse and $w$ is the line through $P$ perpendicular to $u_1 + u_2$, the external bisector of the angle $F_1 P F_2$. Items 1 and 2 then say that $w$ is the tangent to $\mathcal{E}$ at $P$, the limiting position of the chord $PQ$ as $Q$ tends to $P$ along $\mathcal{E}$, and items 3 and 4 that the tangent at $P$ makes equal angles with $PF_1$ and $PF_2$, and a ray from one focus reflects at $P$ through the other.

## Proof sketch

The reflection $F_1'$ of $F_1$ in $w$ lies on the ray from $F_2$ through $P$ at distance $2a$ from $F_2$, and for $X \in w$ with $X \ne P$ the strict triangle inequality gives $|XF_1| + |XF_2| = |XF_1'| + |XF_2| > |F_1' F_2| = 2a$. So $w$ meets the closed convex region $\{X : |XF_1| + |XF_2| \le 2a\}$ only at $P$, and the only such line through a point of the smooth boundary curve $\mathcal{E}$ is its tangent there.

## Sources

- *Ellipse*, Wikipedia, https://en.wikipedia.org/wiki/Ellipse, section "Focus-to-focus reflection property".
- K. S. Kedlaya, *Geometry Unbound*, version of 17 January 2006, <https://kskedlaya.org/geometryunbound/gu-060118.pdf>, Section 11.3, Problem 1.
- S. L. Loney, *The Elements of Coordinate Geometry*, Macmillan, 1905, Art. 149 (the tangent at $P$ as the limiting position of the chord $PQ$) and Art. 270 (a) (the tangent and normal at a point of an ellipse bisect the external and internal angles between its focal distances).

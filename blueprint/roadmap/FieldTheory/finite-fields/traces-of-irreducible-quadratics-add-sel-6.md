# $U_q + U_q = \mathbb{F}_q$ for $q \ge 15$

Let $K$ be a finite field with at least $15$
elements. Then every element of $K$ is $s + s'$ for some $s, s' \in K$ such that $x^2 - sx + 1$ and
$x^2 - s'x + 1$ are irreducible in $K[x]$.

This is Poonen's argument for large $q$ made explicit, with the explicit Weierstrass cubic
$E_a \colon Y^2 + aXY = X^3 - 2X^2 + X$ in place of his curve $X$: for $a \ne 0$ the affine points
of $E_a$, apart from $(0, 0)$, $(1, 0)$ and $(1, -a)$, correspond to the triples $(s, y, z)$ with
$y^2 - sy + 1 = 0$ and $z^2 - (a - s)z + 1 = 0$, and inclusion–exclusion over the roots gives
$\sum_s (2 - N(s))(2 - N(a - s)) = M_a + 1$, where $N(s)$ is the number of roots of $x^2 - sx + 1$
in $K$ and $M_a$ the number of affine points of $E_a$. If $a \notin U_q + U_q$ the sum is at most
$8$. For $a \notin \{0, \pm 4\}$ the curve $E_a$ has discriminant $a^2(a^2 - 16) \ne 0$, so it is an
elliptic curve with $M_a + 1$ points, and the Hasse bound
(`MathlibExt.AlgebraicGeometry.EllipticCurve.HasseBoundWanted.hasse_bound`) gives
$(q + 1 - (M_a + 1))^2 \le 4q$, impossible with $M_a + 1 \le 8$ for $q \ge 15$; for $a = 4 \ne 0$
the curve has at least $q - 2$ affine points, $a = -4$ follows by $U_q = -U_q$, and $a = 0$ from
`FiniteField.zero_mem_tracesOfIrreducibleQuadratics_add_self`. Poonen's Hasse-bound step works for
$q \ge 23$; this count works for $q \ge 15$.

## Sources

- B. Poonen, "Characterizing integers among rational numbers with a universal-existential formula", Amer. J. Math. 131 (2009), 675–682, proof of Lemma 2.3, p. 3 of the author's version with the corrections of April 15, 2019 (<https://math.mit.edu/~poonen/papers/ae.pdf>): "In particular, $\overline{X}$ has arithmetic genus 1, and its normalization $X'$ is of genus $\le 1$", and "For any $q \ge 23$, the Hasse bound yields $\#X(\mathbb{F}_q) \ge (q + 1 - 2\sqrt q) - 12 > 0$, so $a \in U_q + U_q$."

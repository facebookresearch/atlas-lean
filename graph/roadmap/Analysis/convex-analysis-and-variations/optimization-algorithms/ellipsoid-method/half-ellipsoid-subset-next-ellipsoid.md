# The central-cut ellipsoid contains the half-ellipsoid

For a positive definite $A$, a centre $a$ and any $c$,

$$
E(a, A) \cap \{x : c^\top x \le c^\top a\} \subseteq E(a', A'),
$$

where $a'$ and $A'$ are the [centre](next-center.md) and [matrix](next-matrix.md) after the central-cut step. The case $n \ge 2$, $c \ne 0$ is the one Goemans states. Goemans verifies it for the unit ball and the cut $x_1 \ge 0$, and reduces the general case by an affine change of variables. For $n \ge 2$ and $c \ne 0$, the proof here works directly with the [inverse of $A'$](next-matrix-inv.md): for $x$ in the half-ellipsoid put $y = x - a$, $q = y^\top A^{-1} y \le 1$ and $t = c^\top y / \sqrt{c^\top A c}$, so that $t \le 0$ and, by the Cauchy–Schwarz inequality for $A^{-1}$, $t^2 \le q$. Then

$$
(x - a')^\top A'^{-1} (x - a') = \frac{n^2 - 1}{n^2} \Bigl( q + \frac{2}{n-1}\, t (t + 1) + \frac{1}{n^2 - 1} \Bigr) \le \frac{n^2 - 1}{n^2} \Bigl( 1 + \frac{1}{n^2 - 1} \Bigr) = 1 ,
$$

because $-1 \le t \le 0$.

For $c = 0$ the centre is unchanged and $A' = \frac{n^2}{n^2-1} A$, whose ellipsoid contains $E(a, A)$. At $n = 1$, Lean's convention $x / 0 = 0$ makes $A' = 0$, so $E(a', A')$ is the whole line; at $n = 0$ every $c$ is $0$.

## Sources

- M. X. Goemans, *Lecture notes on the ellipsoid algorithm*, MIT 18.433 Combinatorial Optimization, Handout 19 (4 May 2009), <https://math.mit.edu/~goemans/18433S09/ellipsoid.pdf>, the computation before the proof of Lemma 7.1 and equations (4)-(5).

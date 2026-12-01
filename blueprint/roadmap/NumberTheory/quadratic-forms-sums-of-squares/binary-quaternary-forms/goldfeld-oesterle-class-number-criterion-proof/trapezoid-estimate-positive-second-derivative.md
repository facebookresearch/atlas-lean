# A trapezoid estimate by the increasing part of the derivative

Let $h : \mathbb{R} \to \mathbb{R}$ be differentiable, and suppose that $h' = u - v$ with $u, v : \mathbb{R} \to \mathbb{R}$ continuous and
nondecreasing. Then for every real $a$ and every integer $N \ge 0$, the trapezoid rule with $N$ unit steps on $[a, a + N]$
exceeds the integral by at most $(u(a + N) - u(a))/8$:

$$\frac{h(a) + h(a + N)}{2} + \sum_{k = 1}^{N - 1} h(a + k) - \int_a^{a + N} h \le \frac{u(a + N) - u(a)}{8}.$$

The argument (recomputed). The trapezoid error $E(g) = \frac{g(n) + g(n+1)}{2} - \int_n^{n+1} g$ of a cell $[n, n + 1]$ is linear in $g$. Let $U$ and $V$ be
antiderivatives of the continuous functions $u$ and $v$ with $h = U - V$ (possible since $(h - U + V)' = 0$); they are convex, as $u$
and $v$ are nondecreasing.
For a convex differentiable $g$ on $[n, n + 1]$ with midpoint $m$, $g$ lies above its tangent lines at $n$ and at $n + 1$, so
$\int_n^{n+1} g \ge \int_n^m \bigl(g(n) + g'(n)(t - n)\bigr) dt + \int_m^{n+1} \bigl(g(n+1) - g'(n+1)(n + 1 - t)\bigr) dt = \frac{g(n) + g(n+1)}{2} - \frac{g'(n+1) - g'(n)}{8}$,
that is $E(g) \le \frac{g'(n+1) - g'(n)}{8}$; and $g$ lies below its chord, so $E(g) \ge 0$ (the Hermite–Hadamard
inequality). Hence $E(h) = E(U) - E(V) \le \frac{u(n+1) - u(n)}{8}$ on each cell $[n, n + 1] = [a + k, a + k + 1]$, and
the trapezoid errors of the cells add up to the left side above, while the right sides telescope.

## Sources

- The tangent and chord inequalities for convex functions are standard; the estimate is recomputed for the proof of Oesterlé's first example, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to [Oe], [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).

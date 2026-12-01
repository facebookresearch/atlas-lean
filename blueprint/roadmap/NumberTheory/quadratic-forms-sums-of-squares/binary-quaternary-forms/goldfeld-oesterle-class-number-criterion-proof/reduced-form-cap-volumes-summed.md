# Summing the cap volumes of a reduced form

For $D > 0$ and $y \ge 0$,

$$\sum_{n \ge 1} \frac43 \Bigl(y - \frac{D n^2}{4}\Bigr)_+^{3/2} \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8},$$

where $x_+ = \max(x, 0)$.

The argument (recomputed). Let $h(v) = \frac43 (y - D v^2/4)_+^{3/2}$, $V = 2\sqrt{y/D}$ and $c = V/\sqrt2$. For $v \ge 0$,
$h'(v) = -D v (y - D v^2/4)_+^{1/2}$, which decreases on $[0, c]$ and increases on $[c, \infty)$ to $0$ (compare
$v^2 (y - D v^2/4)$ at two points: the difference has the sign of $y - D(v_1^2 + v_2^2)/4$). Extending $h$ by $h(0)$ to $v < 0$,
$h' = u - w$ with $u(v) = h'(\max(v, c))$ and $w = u - h'$ continuous and nondecreasing, so
[the trapezoid estimate](trapezoid-estimate-positive-second-derivative.md) on $[0, N]$, $N \ge V$, gives
$\frac{h(0)}{2} + \sum_{n \ge 1} h(n) - \int_0^\infty h \le -\frac{h'(c)}{8} = \frac{\sqrt D\, y}{8}$, with $h(0)/2 = \frac23 y^{3/2}$. Rescaling $v = V u$,
$\int_0^\infty h = \frac43 y^{3/2} V \int_0^1 (1 - u^2)^{3/2} \, du = \frac{\pi y^2}{2\sqrt D}$; the last integral is $\frac{3\pi}{16}$, since
$\bigl(u (1 - u^2)^{3/2}\bigr)' = 4 (1 - u^2)^{3/2} - 3 (1 - u^2)^{1/2}$ and $\int_0^1 \sqrt{1 - u^2} \, du = \frac\pi4$.

## Proof depends on

- [A trapezoid estimate by the increasing part of the derivative](trapezoid-estimate-positive-second-derivative.md)

## Sources

- Recomputed for the proof of Oesterlé's first example, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to [Oe], [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).

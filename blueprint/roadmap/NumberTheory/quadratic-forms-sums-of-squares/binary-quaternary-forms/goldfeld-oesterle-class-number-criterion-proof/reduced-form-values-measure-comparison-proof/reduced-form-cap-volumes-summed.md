# Summing the cap volumes of a reduced form

For $D > 0$ and $y \ge 0$,

$$\sum_{n \ge 1} \frac43 \Bigl(y - \frac{D n^2}{4}\Bigr)_+^{3/2} \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8},$$

where $x_+ = \max(x, 0)$.

The argument. Let $h(v) = \frac43 (y - D v^2/4)_+^{3/2}$, $V = 2\sqrt{y/D}$ and $v_0 = V/\sqrt2$. For $v \ge 0$,
$h'(v) = -D v (y - D v^2/4)_+^{1/2}$, which decreases on $[0, v_0]$ and increases on $[v_0, \infty)$ to $0$ (compare
$v^2 (y - D v^2/4)$ at two points: the difference has the sign of $y - D(v_1^2 + v_2^2)/4$). Extending $h$ by $h(0)$ to $v < 0$,
$h' = u - w$ with $u(v) = h'(\max(v, v_0))$ and $w = u - h'$ continuous and nondecreasing, so
[the trapezoid estimate](../../../../../Analysis/asymptotic-analysis/trapezoidal-error-le-sub-div-eight.md) on $[0, N]$, for an integer $N \ge \max(1, V)$, gives
$\frac{h(0)}{2} + \sum_{n \ge 1} h(n) - \int_0^\infty h \le -\frac{h'(v_0)}{8} = \frac{\sqrt D\, y}{8}$, with $h(0)/2 = \frac23 y^{3/2}$. Rescaling $v = V u$,
$\int_0^\infty h = \frac43 y^{3/2} V \int_0^1 (1 - u^2)^{3/2} \, du = \frac{\pi y^2}{2\sqrt D}$; the last integral is $\frac{3\pi}{16}$, since
$\bigl(u (1 - u^2)^{3/2}\bigr)' = 4 (1 - u^2)^{3/2} - 3 (1 - u^2)^{1/2}$ and $\int_0^1 \sqrt{1 - u^2} \, du = \frac\pi4$.

## Proof depends on

- [A trapezoid estimate by the increasing part of the derivative](../../../../../Analysis/asymptotic-analysis/trapezoidal-error-le-sub-div-eight.md)

## Sources

- Source: none; the proof is worked out here.

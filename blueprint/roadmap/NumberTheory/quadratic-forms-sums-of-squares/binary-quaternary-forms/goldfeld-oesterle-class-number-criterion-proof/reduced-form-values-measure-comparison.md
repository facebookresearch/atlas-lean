# Comparing the values of a reduced form with a continuous measure

Let $q(m, n) = a m^2 + b m n + c n^2$ with integers $|b| \le a \le c$ (for instance a [Gauss-reduced](../binary-quadratic-forms/is-gauss-reduced.md) form) and
$a > 0$, so that $d = 4ac - b^2 > 0$. Let $\mu = \sum_{(m, n) \in \mathbb{Z} \times \mathbb{Z}_{\ge 1}} \delta_{q(m, n)}$, and let $\mu'$ be the sum of
$(\pi/2) \delta_{\sqrt d/2}$ and of the measure of density $\pi/\sqrt d$ with respect to Lebesgue measure on $[\sqrt d/2, \infty)$. Then for
every $x \ge 0$

$$\int_0^x \mu((0, t]) \, dt \le \int_0^x \mu'((0, t]) \, dt.$$

Here $n \ge 1$ is written `k + 1` for `k : ℕ`, the integrals are lower Lebesgue integrals over `Ioc 0 x`, and $\mu((0, t])$ is
$\mu([0, t])$, as $q > 0$. The left side is $\sum_{n \ge 1} \sum_m (x - q(m, n))_+$ and the right side $\pi (x^2 - d/4)_+/(2\sqrt d)$. For
$\operatorname{Re} s > 1$ the transforms are $\hat\mu(s) = \sum q(m, n)^{-s}$ and $\hat\mu'(s) = (\pi/2) (s/(s - 1)) (\sqrt d/2)^{-s}$; they are not part of
this statement.

Oesterlé, §3.3, Exemples 1) (p. 316): "on a $\int_0^x \mu([0,t]) dt \le \int_0^x \mu'([0,t]) dt$ pour tout $x > 0$ (loc. cit.)",
the reference being to his announced article [Oe] (*Résolution effective du problème du nombre de classes des corps
quadratiques imaginaires*), to which the exposé defers the proof; and §1.3 (p. 312): "On peut montrer (cf. [Oe]) que l'on a
$\int_0^A N_q(t) dt \le \int_{\sqrt d/2}^A \frac{\pi t}{\sqrt d} dt$ pour tout $A \ge \frac{\sqrt d}{2}$", together with
"$N_q(t)$ … est nul pour $t < c$ (et a fortiori pour $t < \frac{\sqrt d}{2}$) ; il est équivalent à $\frac{\pi t}{\sqrt d}$ lorsque $t$ tend
vers $+\infty$".

The transforms are recomputed: $\hat\mu'(s) = \frac{\pi}{2} (\frac{\sqrt d}{2})^{-s} + \frac{\pi}{\sqrt d} \int_{\sqrt d/2}^\infty t^{-s} \, dt
= \frac{\pi}{2} (\frac{\sqrt d}{2})^{-s} \bigl(1 + \frac{1}{s - 1}\bigr)$. So is the equivalence of the two sides:
$\mu'([0, t]) = \pi t/\sqrt d$ for $t \ge \sqrt d/2$.

The inequality (recomputed; only $a > 0$ and $|b| \le a \le c$ are used). Write $f_+ = \max(f, 0)$, so that
$\int_0^x \mu([0, t]) \, dt = \sum_{n \ge 1} \sum_{m} (x - q(m, n))_+$. Replacing $m$ by $-m$ we may take $b \ge 0$. Put
$\varepsilon = b/a \in [0, 1]$, $\gamma = c/a \ge 1$, $D = d/a^2 = 4\gamma - \varepsilon^2 \in [3, 4\gamma]$ and $y = x/a$, so that
$q(m, n) = a Q(m, n)$ with

$$Q(m, n) = m^2 + \varepsilon m n + \gamma n^2 = \Bigl(m + \frac{\varepsilon n}{2}\Bigr)^2 + \frac{D n^2}{4}.$$

Dividing by $a$, the claim is that $\Lambda(y) = \sum_{n \ge 1} \sum_m (y - Q(m, n))_+$ is at most
$P(y) = \frac{\pi}{2\sqrt D}\bigl(y^2 - \frac D4\bigr)$ for $y \ge \sqrt D/2$ (for $y < \sqrt D/2$ both sides vanish, as below). For
$n \ge 1$ one has $Q(m, n) \ge \gamma$: for $n = 1$, $m^2 + \varepsilon m \ge 0$, and for $n \ge 2$, $Q(m, n) \ge D n^2/4 \ge D \ge 3\gamma$.
So $\Lambda(y) = 0$ for $y \le \gamma$, while $P(y) \ge 0$ for $y \ge \sqrt D/2$, and $\sqrt D/2 \le \sqrt\gamma \le \gamma$. Assume $y \ge \gamma$.

*Step 1 (one row).* For $R \ge 0$ and $\beta \in \mathbb{R}$,
$S(R, \beta) = \sum_m (R - (m + \beta)^2)_+ \le \frac43 R^{3/2} + \frac{\sqrt R}{3} + \frac{\zeta(3)}{\pi^3}$, by
[the lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md).

*Step 2 (all rows).* Row $n$ is $S(R_n, \varepsilon n/2)$ with $R_n = y - D n^2/4$, and only the $n$ with $1 \le n < V = 2\sqrt{y/D}$
contribute. Let $h(v) = \frac43 (y - D v^2/4)_+^{3/2} = \frac43 R_v^{3/2}$, so that by Step 1

$$\Lambda(y) \le \sum_{n \ge 1} h(n) + \frac13 \sum_{1 \le n < V} \sqrt{R_n} + \frac{\zeta(3)}{\pi^3} V.$$

As $v \mapsto \sqrt{(y - Dv^2/4)_+}$ decreases, $\sum_{n \ge 1} \sqrt{R_n} \le \int_0^V \sqrt{y - D v^2/4} \, dv = \frac{\pi y}{2\sqrt D}$. For the first sum,
$h = c_0 (V^2 - v^2)_+^{3/2}$ with $c_0 = \frac43 (D/4)^{3/2}$, $\int_0^\infty h = \frac{3\pi}{16} c_0 V^4 = \frac{\pi y^2}{2\sqrt D}$, and $h$ is differentiable on
$\mathbb{R}$ with $h'(v) = -3 c_0 v (V^2 - v^2)_+^{1/2}$, which decreases on $[0, c]$, $c = V/\sqrt2$, and increases on $[c, \infty)$, where it
reaches $0$ at $V$. So $h' = u - w$ with $u(v) = h'(\max(v, c))$ and $w(v) = u(v) - h'(v)$ continuous and nondecreasing, and
[the trapezoid estimate](trapezoid-estimate-positive-second-derivative.md) on $[0, N]$, $N \ge V$ (where $h(N) = 0$ and $\int_N^\infty h = 0$), gives

$$\frac{h(0)}{2} + \sum_{n \ge 1} h(n) - \int_0^\infty h \le \frac{u(N) - u(0)}{8} = -\frac{h'(c)}{8} = \frac{3}{16} c_0 V^2 = \frac{\sqrt D\, y}{8}.$$

Since $h(0)/2 = \frac23 y^{3/2}$, this is [summing the row bounds](reduced-form-row-bounds-summed.md), and as
$P(y) = \frac{\pi y^2}{2\sqrt D} - \frac{\pi\sqrt D}{8}$, it follows that $\Lambda(y) \le P(y)$ as soon as

$$\text{(C)} \qquad \frac23 y^{3/2} \ge \frac{\sqrt D\, y}{8} + \frac{\pi y}{6\sqrt D} + \frac{2\zeta(3)}{\pi^3}\sqrt{\frac yD} + \frac{\pi\sqrt D}{8}.$$

*Step 3 ($y \ge 3.5$).* With $3 \le D \le 4\gamma \le 4y$ and $\frac{2\zeta(3)}{\pi^3} \le \frac{1}{3\pi}$ (as $\zeta(3) \le \zeta(2) = \pi^2/6$), the right side of (C)
is at most $\frac14 y^{3/2} + \frac{\pi}{6\sqrt3} y + \bigl(\frac{1}{3\pi\sqrt3} + \frac\pi4\bigr)\sqrt y \le \frac14 y^{3/2} + 0.3023\, y + 0.8467 \sqrt y$, and
$\frac{5}{12} y - 0.3023\sqrt y - 0.8467 \ge 0$ for $\sqrt y \ge 1.8708$, in particular for $y \ge 3.5$.

*Step 4 ($y \ge \gamma + 2$ and $y \le 3.5$).* Then $y \ge 3$ and $\sqrt3 \le \sqrt D \le 2\sqrt\gamma \le 2\sqrt{y - 2} \le 2\sqrt{1.5}$, so the terms of the right side of
(C) are at most $\frac{2\sqrt{1.5} \cdot 3.5}{8} + \frac{3.5\pi}{6\sqrt3} + \frac{1}{3\pi}\sqrt{\frac{3.5}{3}} + \frac{2\sqrt{1.5}\,\pi}{8} \le 1.0717 + 1.0580 + 0.1146 + 0.9619 = 3.2062$,
less than $3.4641 = \frac23 3^{3/2} \le \frac23 y^{3/2}$.

*Step 5 ($y \le \gamma + 2$),* [the values of a reduced form just above its minimum](../binary-quadratic-forms/tsum-tsum-max-sub-le-of-le-add-two.md). Put $s = y - \gamma \in [0, 2]$. Rows $n \ge 2$ contribute nothing, as $Q(m, n) \ge D \ge 4\gamma - 1 \ge \gamma + 2$,
and in row $1$ the terms $|m| \ge 2$ contribute nothing, as $m^2 + \varepsilon m \ge 2 \ge s$. So
$\Lambda(y) = s + (s - 1 + \varepsilon)_+ + (s - 1 - \varepsilon)_+$ (the terms $m = 0, -1, 1$). Since $(\gamma + s)^2 - D/4 = \gamma^2 - \gamma +
\varepsilon^2/4 + 2\gamma s + s^2 \ge 0$ and $\sqrt D \le 2\sqrt\gamma$, $P(y) \ge \frac\pi4 \bigl(t^3 - t + 2st + (s^2 + \varepsilon^2/4)/t\bigr)$ with $t = \sqrt\gamma \ge 1$;
the $t$-derivative of the right side is $\frac\pi4 (3t^2 - 1 + 2s - (s^2 + \varepsilon^2/4)/t^2) \ge \frac\pi4 (\frac74 + 2s - s^2) > 0$, so it is at
least its value at $t = 1$, $T = \frac\pi4 (s^2 + 2s + \varepsilon^2/4)$. Finally $\Lambda(y) \le T$:
- for $s \le 1 - \varepsilon$, $T - s = \frac\pi4 s^2 + (\frac\pi2 - 1) s + \frac{\pi\varepsilon^2}{16} \ge 0$;
- for $1 - \varepsilon \le s \le 1 + \varepsilon$, $T - (2s - 1 + \varepsilon) = \frac\pi4 s^2 + (\frac\pi2 - 2) s + 1 - \varepsilon + \frac{\pi\varepsilon^2}{16}$, whose minimum over $s$ is
  $1 - \varepsilon + \frac{\pi\varepsilon^2}{16} - \frac{(2 - \pi/2)^2}{\pi}$, decreasing in $\varepsilon \in [0, 1]$ and equal to $\frac\pi{16} - \frac{(2 - \pi/2)^2}{\pi} > 0.137$ at $\varepsilon = 1$;
- for $s \ge 1 + \varepsilon$, $T - (3s - 2) \ge \frac\pi4 s^2 + (\frac\pi2 - 3) s + 2 > 0$, its discriminant $(\frac\pi2 - 3)^2 - 2\pi$ being negative.

Steps 3–5 cover every $y \ge \gamma$: if $y < 3.5$ then either $y \le \gamma + 2$ or $3 \le y \le 3.5$ with $y \ge \gamma + 2$. Equality
holds for $q = a(x^2 + y^2)$ at $x = a$.

## Depends on

- [Gauss-reduced binary quadratic forms](../binary-quadratic-forms/is-gauss-reduced.md)

## Proof depends on

- [Lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md), for Step 1
- [A trapezoid estimate by the increasing part of the derivative](trapezoid-estimate-positive-second-derivative.md), for Step 2
- [Summing the row bounds of a reduced form](reduced-form-row-bounds-summed.md), for Step 2
- [The values of a reduced form just above its minimum](../binary-quadratic-forms/tsum-tsum-max-sub-le-of-le-add-two.md), for Step 5

## Sources

- The proof above is recomputed.

- Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §1.3 (p. 312) and §3.3, Exemples 1) (p. 316), [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).

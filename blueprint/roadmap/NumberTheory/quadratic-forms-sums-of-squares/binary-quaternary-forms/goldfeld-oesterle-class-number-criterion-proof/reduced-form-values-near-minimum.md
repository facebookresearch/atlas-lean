# The values of a reduced form just above its minimum

Let $0 \le \varepsilon \le 1$ and $\gamma \ge 1$, put $D = 4\gamma - \varepsilon^2$ and $Q(m, n) = m^2 + \varepsilon m n + \gamma n^2$. Then for
$\gamma \le y \le \gamma + 2$

$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \bigl(y - Q(m, n)\bigr)_+ \le \frac{\pi}{2\sqrt D} \Bigl(y^2 - \frac D4\Bigr).$$

The argument (recomputed). Put $s = y - \gamma \in [0, 2]$. Rows $n \ge 2$ contribute nothing, as $Q(m, n) \ge D n^2/4 \ge D \ge 4\gamma - 1 \ge \gamma + 2$,
and in row $1$ the terms $|m| \ge 2$ contribute nothing, as $m^2 + \varepsilon m \ge 2 \ge s$. So the left side is
$s + (s - 1 + \varepsilon)_+ + (s - 1 - \varepsilon)_+$ (the terms $m = 0, -1, 1$). Since $(\gamma + s)^2 - D/4 = \gamma^2 - \gamma + \varepsilon^2/4 + 2\gamma s + s^2 \ge 0$
and $\sqrt D \le 2\sqrt\gamma$, the right side is at least $\frac\pi4 \bigl(t^3 - t + 2st + (s^2 + \varepsilon^2/4)/t\bigr)$ with $t = \sqrt\gamma \ge 1$; its
$t$-derivative is $\frac\pi4 (3t^2 - 1 + 2s - (s^2 + \varepsilon^2/4)/t^2) \ge \frac\pi4 (\frac74 + 2s - s^2) > 0$, so it is at least its value at $t = 1$,
$T = \frac\pi4 (s^2 + 2s + \varepsilon^2/4)$. Finally:
- for $s \le 1 - \varepsilon$, $T - s = \frac\pi4 s^2 + (\frac\pi2 - 1) s + \frac{\pi\varepsilon^2}{16} \ge 0$;
- for $1 - \varepsilon \le s \le 1 + \varepsilon$, $T - (2s - 1 + \varepsilon) = \frac\pi4 s^2 + (\frac\pi2 - 2) s + 1 - \varepsilon + \frac{\pi\varepsilon^2}{16}$, whose minimum over $s$ is
  $1 - \varepsilon + \frac{\pi\varepsilon^2}{16} - \frac{(2 - \pi/2)^2}{\pi}$, decreasing in $\varepsilon \in [0, 1]$ and equal to $\frac\pi{16} - \frac{(2 - \pi/2)^2}{\pi} > 0.137$ at $\varepsilon = 1$;
- for $s \ge 1 + \varepsilon$, $T - (3s - 2) \ge \frac\pi4 s^2 + (\frac\pi2 - 3) s + 2 > 0$, its discriminant $(\frac\pi2 - 3)^2 - 2\pi$ being negative.

## Sources

- Recomputed for the proof of Oesterlé's first example, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to [Oe], [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).

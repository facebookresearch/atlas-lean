# Summing the row bounds of a reduced form

For real $\varepsilon$, $D > 0$ and $y \ge 0$,

$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \Bigl(y - \bigl(m + \tfrac{\varepsilon n}{2}\bigr)^2 - \tfrac{D n^2}{4}\Bigr)_+ \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8} + \frac{\pi y}{6\sqrt D} + \frac{2\zeta(3)}{\pi^3} \sqrt{\frac yD},$$

where $x_+ = \max(x, 0)$.

The argument (recomputed). Put $R_n = y - D n^2/4$ and $V = 2\sqrt{y/D}$; only the rows $1 \le n < V$ contribute, and there are at
most $V$ of them. By [the lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md), row $n$ is at most
$h(n) + \frac13 \sqrt{R_n} + \frac{\zeta(3)}{\pi^3}$ with $h(v) = \frac43 (y - D v^2/4)_+^{3/2}$. As $v \mapsto \sqrt{(y - Dv^2/4)_+}$ decreases,
$\sum_{n \ge 1} \sqrt{R_n} \le \int_0^V \sqrt{y - D v^2/4} \, dv = \frac{\pi y}{2\sqrt D}$. By [summing the cap volumes](reduced-form-cap-volumes-summed.md), $\sum_{n \ge 1} h(n) \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8}$,
and the at most $V = 2\sqrt{y/D}$ terms $\frac{\zeta(3)}{\pi^3}$ give the last term.

## Proof depends on

- [Lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md)
- [Summing the cap volumes of a reduced form](reduced-form-cap-volumes-summed.md)

## Sources

- Recomputed for the proof of Oesterlé's first example, Joseph Oesterlé, *Nombres de classes des corps quadratiques imaginaires*, Séminaire Bourbaki, vol. 1983/84, exposé 631, Astérisque 121–122 (1985), 309–323, §3.3, Exemples 1) (p. 316), whose proof the exposé defers to [Oe], [https://www.numdam.org/item/SB_1983-1984__26__309_0/](https://www.numdam.org/item/SB_1983-1984__26__309_0/).

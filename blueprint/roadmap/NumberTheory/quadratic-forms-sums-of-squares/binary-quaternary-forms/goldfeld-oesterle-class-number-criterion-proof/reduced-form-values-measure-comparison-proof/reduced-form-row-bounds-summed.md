# Summing the row bounds of a reduced form

For real $\varepsilon$, $D > 0$ and $y \ge 0$,

$$\sum_{n \ge 1} \sum_{m \in \mathbb{Z}} \Bigl(y - \bigl(m + \tfrac{\varepsilon n}{2}\bigr)^2 - \tfrac{D n^2}{4}\Bigr)_+ \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8} + \frac{\pi y}{6\sqrt D} + \frac{2\zeta(3)}{\pi^3} \sqrt{\frac yD},$$

where $x_+ = \max(x, 0)$.

The form enters through $Q(m, n) = m^2 + \varepsilon m n + \gamma n^2 = (m + \frac{\varepsilon n}{2})^2 + \frac{D n^2}{4}$, $D = 4\gamma - \varepsilon^2$, a reduced
form divided by its first coefficient: the summand is $(y - Q(m, n))_+$. This is not part of the statement.

The argument. Put $R_n = y - D n^2/4$ and $V = 2\sqrt{y/D}$; only the rows $1 \le n < V$ contribute, and there are at
most $V$ of them. By [the lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md), row $n$ is at most
$h(n) + \frac13 \sqrt{R_n} + \frac{\zeta(3)}{\pi^3}$ with $h(v) = \frac43 (y - D v^2/4)_+^{3/2}$. As $v \mapsto \sqrt{(y - Dv^2/4)_+}$ decreases,
$\sum_{n \ge 1} \sqrt{R_n} \le \int_0^V \sqrt{y - D v^2/4} \, dv = \frac{\pi y}{2\sqrt D}$. By [summing the cap volumes](reduced-form-cap-volumes-summed.md), $\sum_{n \ge 1} h(n) \le \frac{\pi y^2}{2\sqrt D} - \frac23 y^{3/2} + \frac{\sqrt D\, y}{8}$,
and the at most $V = 2\sqrt{y/D}$ terms $\frac{\zeta(3)}{\pi^3}$ give the last term.

## Proof depends on

- [Lattice sums of a parabolic cap](parabolic-cap-lattice-sums.md)
- [Summing the cap volumes of a reduced form](reduced-form-cap-volumes-summed.md)

## Sources

- Source: none; the proof is worked out here.

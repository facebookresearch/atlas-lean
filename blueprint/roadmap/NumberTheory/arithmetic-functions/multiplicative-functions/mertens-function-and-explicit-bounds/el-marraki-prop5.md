# El Marraki's power-of-logarithm step for $|N(x)|$

Let $M$, $N$, $\rho$ be as in
`ElMarraki.Identities` and let $f(q) = \mathrm{elMarrakiF}(A, B, \alpha, \beta, D, q)$.
Let $0 \le \alpha < \beta$ (with $\beta > 0$), $A, B > 0$, $D > 1$, $T > e$, and $x \ge e^T$.
Put $r = (\beta - \alpha)/(\beta + 1)$, $y = \exp(D (\log x)^{(\alpha+1)/(\beta+1)})$, and
$z = x / y$. Assume $|M(u)| \le A u / (\log u)^\alpha$ for all $u \ge u_0$,
$|\rho(v)| \le B v / (\log v)^\beta$ for all $v \ge v_0$, and the explicit threshold conditions:
$0.8 B \le A D^\beta (\log D) T^r$, $D / T^r < 1$, $y \ge \max(e^{20}, v_0)$,
$z \ge \max(1600, u_0)$, $1/(2x) < 0.017 B / (\log y)^\beta$, and
$2.5 A \le (\log z)^\alpha$. Then

$$|N(x)| < \max\bigl(f(0), f(D / T^r)\bigr) \cdot
  \frac{x}{(\log x)^{(\alpha\beta-1)/(\beta+1)}}.$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 5 and Lemma 6, eq. (4.1).

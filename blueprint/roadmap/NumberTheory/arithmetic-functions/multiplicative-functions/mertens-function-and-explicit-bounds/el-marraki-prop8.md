# El Marraki's zero-free-region induction step for $|N(x)|$

Let $M$, $N$, $\rho$ be as
in `ElMarraki.Identities`. Let $\alpha \in \mathbb{N}$, $A, B > 0$, $R > 1$, and $x \ge e^T$.
Put $s = \log\log x$, $w = (\alpha + 1) s - 2\alpha \log s$, $y = \exp(R w^2)$, and
$z = x / y$. Assume $|M(u)| \le A u (\log\log u)^{2\alpha} / (\log u)^\alpha$ for all
$u \ge u_0$, $|\rho(v)| \le B v (\log v / R)^{1/4} / \exp(\sqrt{\log v / R})$ for all
$v \ge v_0$, and the explicit threshold conditions:
$T \ge 2e^2$, $T \ge 4 R^2 (\alpha + 1)^4$,
$T \ge (0.8 B \sqrt{\alpha + 1} / (A \log R))^{5/4}$, $y \ge \max(e^{20}, v_0)$,
$z \ge \max(1600, u_0)$, $1/(2x) < 0.017 B \sqrt{w}\, e^{-w}$, and
$2.5 A \le (\log z)^\alpha / (\log\log z)^{2\alpha}$. Then

$$|N(x)| < \Bigl(2^{\alpha+1} A R (\alpha+1)^2 +
  \frac{6 B \sqrt{\alpha+1}}{\pi^2 (\log T)^{3/2}}\Bigr)
  \frac{x (\log \log x)^{2\alpha+2}}{(\log x)^\alpha}.$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Proposition 8 and Lemma 9, eq. (5.2).

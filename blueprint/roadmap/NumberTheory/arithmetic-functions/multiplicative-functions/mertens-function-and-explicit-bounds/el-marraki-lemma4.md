# Bilinear hyperbola bound for $|N(x)|$

Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`),
$N(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n) \log n$ (`N`), and
$\rho(v) = \psi(v) - \max(0, \lfloor v \rfloor)$ (`rho`, equal to $\psi(v) - \lfloor v \rfloor$
for $v \ge 0$). Given real $x \ge 1$, $y \ge e^{20}$ with $x/y \ge 1600$, constants $A, B > 0$,
and positive nondecreasing functions $g$ on $[x/y, \infty)$ and $h$ on $[y, \infty)$ such that
$|M(u)| \le A u / g(u)$ for $u \ge x/y$ and $|\rho(v)| \le B v / h(v)$ for $v \ge y$, we have

$$|N(x)| < 2x \left( \frac{A \log y}{g(x/y)} + \frac{3 B \log(x/y)}{\pi^2 h(y)} -
  \frac{A \log\log y}{g(x/y)} \left(1 - \frac{1}{\log\log y}
  \left(\frac{0.583 B g(x/y)}{A h(y)} + \frac{B}{2 h(y)} +
    \frac{g(x/y)}{2 A x}\right)\right) \right).$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Lemma 4, eq. (3.6).

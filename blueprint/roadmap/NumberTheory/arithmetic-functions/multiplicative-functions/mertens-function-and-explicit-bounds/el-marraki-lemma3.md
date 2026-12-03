# El Marraki's hyperbola identity for the logarithmically weighted Möbius sum

Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`),
$N(x) = \sum_{1 \le n \le \lfloor x \rfloor} \mu(n) \log n$ (`N`), and
$\rho(v) = \psi(v) - \max(0, \lfloor v \rfloor)$ (`rho`, equal to $\psi(v) - \lfloor v \rfloor$
for $v \ge 0$), where $\mu$ is the Möbius function and $\Lambda$ is the von Mangoldt function.
For every real $x \ge 1$ and $y > 0$,

$$-N(x) - 1 = \sum_{1 \le k \le \lfloor y \rfloor} (\Lambda(k) - 1) M(x/k) +
  \sum_{1 \le j \le \lfloor x/y \rfloor} \mu(j) \rho(x/j) - \rho(y) M(x/y).$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), Lemma 3, eq. (3.4).

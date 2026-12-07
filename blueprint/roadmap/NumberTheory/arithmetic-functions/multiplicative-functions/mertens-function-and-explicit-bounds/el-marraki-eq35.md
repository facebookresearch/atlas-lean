# Partial-summation recovery of $M(x)$ from $N(x)$

Let
$M(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n)$ (`M`) and
$N(u) = \sum_{1 \le n \le \lfloor u \rfloor} \mu(n) \log n$ (`N`). For all real numbers
$1 < C \le x$,

$$M(x) = M(C) - \frac{N(C)}{\log C} + \frac{N(x)}{\log x} +
  \int_C^x \frac{N(u)}{u (\log u)^2}\,du.$$

## Sources

- M. El Marraki, *Fonction sommatoire de la fonction de Möbius, 3. Majorations asymptotiques effectives fortes*, J. Théor. Nombres Bordeaux 7 (1995), eq. (3.5).

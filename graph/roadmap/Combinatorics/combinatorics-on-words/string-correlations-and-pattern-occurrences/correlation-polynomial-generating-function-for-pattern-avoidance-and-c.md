# Correlation-polynomial generating function for pattern avoidance

Let $A$ be a word of length $k \ge 1$ over a finite alphabet of $q$ letters. For $n \ge 0$ let $f(n)$ be the number of words $w$ of length $n$ such that $A$ matches $w$ at no offset, that is, $A$ is a prefix of no suffix of $w$; in particular $f(0) = 1$. Let $c(x) = \sum_r x^{k-r}$, summed over the borders $r$ of $A$: the lengths $1 \le r \le k$ for which the suffix of $A$ of length $r$ equals its prefix of length $r$, $r = k$ included. Then, as formal power series in $x$ with integer coefficients,

$$\Big(\sum_{n \ge 0} f(n)\,x^n\Big)\,\big(x^k + (1 - q x)\,c(x)\big) = c(x).$$

## Remarks

Odlyzko (1985) and Guibas–Odlyzko (1981) assume an alphabet of size $q \ge 2$ and state the generating function in $z = 1/x$ via the autocorrelation polynomial $AA_z = \sum_r z^{r-1}$; the formal power-series identity for any finite alphabet is derived here. The [expected waiting time](string-correlation/lintegral-waiting-time.md) and [Conway's odds for Penney's game](string-correlation/conway-odds.md) have pages of their own.

## Sources

- A. M. Odlyzko, Enumeration of strings, in *Combinatorial Algorithms on Words*, A. Apostolico and Z. Galil (eds.), NATO ASI Series F12, Springer, 1985, 205–228, Sections 3–5. <https://doi.org/10.1007/978-3-642-82456-2_14>
- Original result: L. J. Guibas and A. M. Odlyzko, String overlaps, pattern matching, and nontransitive games, J. Combin. Theory Ser. A 30 (1981), 183–208. <https://doi.org/10.1016/0097-3165(81)90005-4> The generating function and the Penney's game analysis follow Odlyzko (1985), Sections 4 and 5.1.

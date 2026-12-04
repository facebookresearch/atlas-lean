# Correlation-polynomial generating function for pattern avoidance

Let $A$ be a word of length $k \ge 1$ over an alphabet of $q \ge 2$ letters. For $n \ge 0$ let $f(n)$ be the number of words $w$ of length $n$ such that $A$ matches $w$ at no offset, that is, $A$ is a prefix of no suffix of $w$; in particular $f(0) = 1$. Let $c(x) = \sum_r x^{k-r}$, summed over the borders $r$ of $A$: the lengths $1 \le r \le k$ for which the suffix of $A$ of length $r$ equals its prefix of length $r$, $r = k$ included. Then, as formal power series in $x$ with integer coefficients,

$$\Big(\sum_{n \ge 0} f(n)\,x^n\Big)\,\big(x^k + (1 - q x)\,c(x)\big) = c(x).$$

## Remarks

In the source (Odlyzko 1985, Sections 3 and 4, presenting joint work with Guibas), the correlation $XY$ of words $X$ and $Y$ is the binary string of the length of $X$ whose $i$-th bit is $1$ when $Y$, placed under $X$ starting at the $i$-th character of $X$, agrees with $X$ on their overlap; it is read as a polynomial $XY_z$ in $z$, with the leftmost bit most significant, and $AA$ is the autocorrelation of $A$, so that, the $i$-th bit corresponding to the overlap length $r = k - i + 1$, $AA_z = \sum_r z^{r-1}$ over the borders $r$ of $A$. With $F(z) = \sum_{n \ge 0} f(n) z^{-n}$, the source proves (equation (4.2))

$$F(z) = \frac{z\, AA_z}{1 + (z - q)\, AA_z},$$

by solving the relations $(z - q)F(z) + zF_A(z) = z$ and $F(z) = zAA_zF_A(z)$ (equations (4.4a)–(4.4b)) for the generating function $F_A$ of the strings that end with their first occurrence of $A$, and notes that the formula appears, in a different form, in earlier work of Solov'ev.

For fair coin tossing, the expected number of tosses until $A$ first appears is $F(2) = 2AA_2$ (Section 5.1). In Penney's game, for two distinct patterns $A \ne B$ of the same length and a fair coin, the odds that the player choosing $B$ wins are $(AA_2 - AB_2)/(BB_2 - BA_2)$ (equation (5.3)), a formula the source says Conway first proved. The [expected waiting time](string-correlation/lintegral-waiting-time.md) and [Conway's odds for Penney's game](string-correlation/conway-odds.md) have pages of their own.

## Expansion

1. Definitions: correlations and autocorrelations of words and their polynomial readings (Section 3).
2. The relations (4.4a), from appending a letter, and (4.4b), from appending $A$ and locating its first occurrence.
3. Solving them for $F(z)$ and $F_A(z)$ (equations (4.2) and (4.5)), and substituting $z = 1/x$.

## Sources

- A. M. Odlyzko, Enumeration of strings, in *Combinatorial Algorithms on Words*, A. Apostolico and Z. Galil (eds.), NATO ASI Series F12, Springer, 1985, 205–228, Sections 3–5. <https://doi.org/10.1007/978-3-642-82456-2_14>
- Original result: L. J. Guibas and A. M. Odlyzko, String overlaps, pattern matching, and nontransitive games, J. Combin. Theory Ser. A 30 (1981), 183–208. <https://doi.org/10.1016/0097-3165(81)90005-4> The generating function and the Penney's game analysis follow Odlyzko (1985), Sections 4 and 5.1.
